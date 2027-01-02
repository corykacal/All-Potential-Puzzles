#!/usr/bin/env python3
"""printability.py - layer-by-layer FDM check of STLs in PRINT pose (z up, lying on the bed). See README.md."""
import argparse, json, math, os, sys
import numpy as np, trimesh, manifold3d as m3, shapely
from shapely import affinity
from shapely.geometry import Polygon, MultiPolygon, LineString
from shapely.ops import unary_union

EMPTY = Polygon()


def to_manifold(m):
    try:
        M = m3.Manifold(m3.Mesh(np.asarray(m.vertices, np.float32), np.asarray(m.faces, np.uint32)))
        return M if M.status() == m3.Error.NoError and not M.is_empty() and M.volume() > 0 else None
    except Exception:
        return None


def polys(g):
    return [p for p in getattr(g, "geoms", [g]) if p.geom_type == "Polygon" and p.area > 1e-6]


def clean(g):
    return MultiPolygon(polys(g)) if not g.is_empty else EMPTY


def opening(g, r):
    return g.buffer(-r, quad_segs=6).buffer(r * 1.001, quad_segs=6)


def section(man, z):
    g = EMPTY
    for c in man.slice(z).to_polygons():
        if len(c) >= 3:
            g = g.symmetric_difference(Polygon(c).buffer(0))
    return clean(g.buffer(0))


def bridge_split(R, below, step=0.4):
    """R: unsupported region. Try 12 directions; a strand counts as bridged when both its ends land on support.
    Returns (cantilever area, longest bridged strand in the best direction)."""
    sup = below.buffer(0.02); best = None
    for ang in range(0, 180, 15):
        q = affinity.rotate(R, -ang, origin=(0, 0)); s = affinity.rotate(sup, -ang, origin=(0, 0))
        x0, y0, x1, y1 = q.bounds
        n = max(3, min(150, math.ceil((y1 - y0) / step))); dy = (y1 - y0) / n
        hang, span = 0.0, 0.0
        for k in range(n):
            y = y0 + (k + 0.5) * dy
            x = q.intersection(LineString([(x0 - 1, y), (x1 + 1, y)]))
            for c in getattr(x, "geoms", [x]):
                if c.geom_type != "LineString" or c.length < 1e-6:
                    continue
                ends = [shapely.Point(c.coords[0][0] - 0.05, y), shapely.Point(c.coords[-1][0] + 0.05, y)]
                if all(s.intersects(e) for e in ends):
                    span = max(span, c.length)
                else:
                    hang += c.length * dy
        if best is None or (round(hang, 2), span) < (round(best[0], 2), best[1]):
            best = (hang, span, ang)
    return best


def analyse(path, a):
    m = trimesh.load_mesh(path, file_type="stl", process=True)
    r = {"file": os.path.basename(path)}; fails, warns = [], []
    man = to_manifold(m)
    if not m.is_watertight or man is None or m.volume <= 0:
        return dict(r, ok=False, fails=["not a valid watertight solid; nothing else can be trusted"], warns=[])
    z0 = m.bounds[0][2]
    if abs(z0) > 1e-3:
        warns.append(f"lowest point is z={z0:.3f}, not 0; shifted onto the bed for this check")
        man = man.translate((0, 0, -z0)); m.apply_translation((0, 0, -z0))
    H = m.bounds[1][2]; ext = m.extents
    hull = m.convex_hull.vertices[:, :2]
    rect = shapely.MultiPoint(hull).minimum_rotated_rectangle
    c = np.array(rect.exterior.coords); sides = sorted(np.linalg.norm(np.diff(c[:3], axis=0), axis=1))
    r["size"] = [round(float(x), 2) for x in ext]
    if max(ext[:2]) > a.bed:
        (warns if sides[1] <= a.bed else fails).append(f"footprint {ext[0]:.1f}x{ext[1]:.1f} exceeds {a.bed:.0f} bed" + (" unless turned" if sides[1] <= a.bed else ""))
    if H > a.max_height:
        fails.append(f"height {H:.1f} over {a.max_height:.0f}")
    # gross downward faces steeper than the limit (independent cross-check, includes bridges)
    n = m.face_normals[:, 2]; lim = -math.sin(math.radians(90 - a.angle)) - 1e-3
    low = m.triangles[:, :, 2].max(axis=1) < a.layer * 0.5
    r["downfaces_gross_mm2"] = round(float(m.area_faces[(n < lim) & ~low].sum()), 2)

    h = a.layer; N = max(1, int(round(H / h))); reach = h * math.tan(math.radians(a.angle)) * 1.05 + 0.005
    L = []
    for i in range(N):
        g = section(man, (i + 0.5) * h)
        if L and L[-1].equals_exact(g, 1e-4):
            g = L[-1]                       # same object: lets every later step skip unchanged layers
        L.append(g)
    first = L[0]
    r["first_layer_mm2"] = round(first.area, 2); r["first_layer_patches"] = len(polys(first))
    if first.area < a.min_contact:
        warns.append(f"first layer only {first.area:.1f} mm2; may not stick (brim)")
    if first.is_empty:
        fails.append("no first layer contact")
    elif not first.convex_hull.buffer(0.01).contains(shapely.Point(*m.center_mass[:2])):
        fails.append("centre of mass is outside the first-layer footprint; it tips over")
    elif H / math.sqrt(first.minimum_rotated_rectangle.area) > 4:
        warns.append("tall on a small footprint; may wobble")

    over, islands, bridges, maxreach = [], [], [], 0.0
    for i in range(1, N):
        up, dn = L[i], L[i - 1]
        if up is dn:
            continue
        z = round(i * h, 3); keep = []
        for p in polys(up):
            if p.intersection(dn).area < 1e-3:
                islands.append(dict(z=z, area=round(p.area, 3), at=[round(v, 1) for v in p.representative_point().coords[0]]))
            else:
                keep.append(p)
        up = MultiPolygon(keep)
        U = up.difference(dn.buffer(reach, join_style="mitre"))
        U = [p for p in polys(U) if not p.buffer(-0.004).is_empty]
        if not U:
            continue
        D = up.difference(dn)               # everything new in this layer
        for p in polys(D):
            if not any(p.intersects(u) for u in U):
                continue
            hang, span, ang = bridge_split(p, dn)
            at = [round(v, 1) for v in p.representative_point().coords[0]]
            if span > 0.8:
                bridges.append(dict(z=z, span=round(span, 2), area=round(p.area - hang, 2), at=at))
            if hang > max(0.02, 0.02 * p.area):
                out = max(dn.distance(shapely.Point(q)) for q in p.exterior.coords)
                maxreach = max(maxreach, out)
                over.append(dict(z=z, area=round(hang, 2), reach=round(out, 2), at=at))
    tot = sum(o["area"] for o in over)
    r.update(overhang_mm2=round(tot, 2), overhang_max_reach_mm=round(maxreach, 2), longest_bridge_mm=max([b["span"] for b in bridges], default=0),
             islands=len(islands))
    r["overhangs"] = sorted(over, key=lambda o: -o["area"])[:8]; r["bridges"] = sorted(bridges, key=lambda o: -o["span"])[:8]; r["island_list"] = islands[:12]
    if islands:
        fails.append(f"{len(islands)} loose island start(s), first at z={islands[0]['z']} xy={islands[0]['at']} area={islands[0]['area']}")
    if tot > a.max_overhang or maxreach > a.max_reach:
        w = r["overhangs"][0]; fails.append(f"unsupported overhang {tot:.1f} mm2, reach {maxreach:.2f} mm; worst z={w['z']} xy={w['at']}")
    elif tot > 0.5:
        warns.append(f"small overhang {tot:.1f} mm2, reach {maxreach:.2f} mm")
    if r["longest_bridge_mm"] > a.max_bridge:
        b = r["bridges"][0]; fails.append(f"bridge {b['span']} mm > {a.max_bridge} at z={b['z']} xy={b['at']}")

    # thin walls: what a disc of the given width cannot reach, lasting several layers (so dome tips do not count)
    need = max(1, round(0.8 / h)); ladder = sorted({0.45, 0.8, a.min_wall, 1.6, 2.0, 3.0})
    def thin_at(w):
        hist, out, memo = [], [], (None, None)
        for i, g in enumerate(L):
            if memo[0] is not g:
                t = [p for p in polys(g.difference(opening(g, w / 2 * 0.985))) if p.area > 0.45 * w * w or p.length > 5 * w]
                # a neck: opening tears one piece in two
                for p in polys(g):
                    o = polys(opening(p, w / 2 * 0.985))
                    if len(o) != 1:
                        t += [q for q in polys(p.difference(unary_union(o) if o else EMPTY)) if not o or sum(q.buffer(0.02).intersects(k) for k in o) > 1]
                memo = (g, unary_union(t) if t else EMPTY)
            hist = (hist + [memo[1]])[-need:]
            if len(hist) == need or N < need:
                x = hist[0]
                for q in hist[1:]:
                    if x.is_empty: break
                    if q is not x: x = x.intersection(q)
                x = [p for p in polys(x) if p.area > 0.02]
                if x:
                    b = max(x, key=lambda p: p.area)
                    out.append((round(b.area, 2), round((i - len(hist) + 1) * h, 2), [round(v, 1) for v in b.representative_point().coords[0]]))
                    if w > a.min_wall: return out      # only the yes/no matters up here
        return out
    lo = 0.0; r["min_wall_mm"] = f">={ladder[-1]}"
    for w in ladder:
        t = thin_at(w)
        if t:
            r["min_wall_mm"] = f"{lo}-{w}"
            if w <= a.min_wall + 1e-9:
                b = max(t); r["thin_at"] = dict(z=b[1], xy=b[2], area=b[0])
                fails.append(f"wall thinner than {w} mm (range {lo}-{w}) near z={b[1]} xy={b[2]}")
            break
        lo = w
    # thin floors / roofs: material that starts and ends within min_floor
    k = math.ceil(a.min_floor / h - 1e-9)
    for i in range(N):
        prev = L[i - 1] if i else EMPTY
        if i and L[i] is prev:
            continue
        x = L[i].difference(prev) if i else L[i]
        for j in range(i + 1, i + k):
            x = x.difference(x.difference(L[j])) if j < N and L[j] is not L[i] else (x if j < N else EMPTY)
        t = [p for p in polys(opening(L[i].difference(prev).difference(x), 0.4)) if p.area > 1]
        if t:
            b = max(t, key=lambda p: p.area)
            warns.append(f"floor/skin thinner than {a.min_floor} mm at z={i * h:.2f} xy={[round(v, 1) for v in b.representative_point().coords[0]]} area={b.area:.1f}"); break
    return dict(r, ok=not fails, fails=fails, warns=warns)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("paths", nargs="+", help="STL files or folders"); p.add_argument("--layer", type=float, default=0.2)
    p.add_argument("--angle", type=float, default=45, help="steepest self-supporting overhang, degrees from vertical")
    p.add_argument("--max-bridge", type=float, default=12); p.add_argument("--max-overhang", type=float, default=15, help="mm2 total")
    p.add_argument("--max-reach", type=float, default=1.2, help="mm a ledge may stick out unsupported")
    p.add_argument("--min-wall", type=float, default=1.2); p.add_argument("--min-floor", type=float, default=0.8)
    p.add_argument("--min-contact", type=float, default=50); p.add_argument("--bed", type=float, default=220); p.add_argument("--max-height", type=float, default=250)
    p.add_argument("--json"); a = p.parse_args()
    files = []
    for x in a.paths:
        if os.path.isdir(x): files += sorted(os.path.join(x, f) for f in os.listdir(x) if f.lower().endswith(".stl"))
        elif os.path.isfile(x): files.append(x)
        else: print("INPUT ERROR  no such path", x); sys.exit(2)
    if not files: print("INPUT ERROR  no STL files"); sys.exit(2)
    out = []
    for f in files:
        r = analyse(f, a); out.append(r)
        print(f"{'PASS' if r['ok'] else 'FAIL'}  {r['file']}  " + "  ".join(f"{k}={r[k]}" for k in
              ("size", "first_layer_mm2", "first_layer_patches", "overhang_mm2", "overhang_max_reach_mm", "longest_bridge_mm", "islands", "min_wall_mm", "downfaces_gross_mm2") if k in r))
        for x in r["fails"]: print("      FAIL", x)
        for x in r["warns"]: print("      warn", x)
    if a.json: json.dump(out, open(a.json, "w"), indent=1)
    bad = sum(not r["ok"] for r in out); print(f"\n{'FAIL' if bad else 'OK'}: {len(out) - bad}/{len(out)} parts printable"); sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
