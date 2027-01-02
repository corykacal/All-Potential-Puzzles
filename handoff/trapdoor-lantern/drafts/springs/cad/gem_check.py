#!/usr/bin/env python3
"""Quasi-static marble check, read from the exported STLs only (no dimensions from the generator except heights found by slicing).
python3 gem_check.py OUT/stl            every pair: wheel0>1, 1>2, 2>3, 3>base, and roof>wheel0 for loading
A marble centre is allowed when it is at least one radius from the floor (with its hole) and from everything above the floor that pushes it.
For each relative turn: where does the marble roll to by gravity, does it fall, and could friction jam it if the wheel is turned back just then.
Turning onward always opens the gap, so a marble that hangs is freed by going on to the click."""
import sys, json, math, numpy as np, trimesh, shapely
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "../../../shared"))
from check import to_manifold, pose_matrix
from printability import section
from shapely import affinity
D = sys.argv[1]; load = lambda n: to_manifold(trimesh.load_mesh(f"{D}/{n}.stl"))
def lower_edge(man, z0, bearing, rp=16.4):   # height above the floor where the walls that push the marble begin, by bisection on the free way along the turn
    c = np.array([rp * math.cos(math.radians(bearing)), rp * math.sin(math.radians(bearing))]); t = np.array([-c[1], c[0]]) / rp; ray = shapely.LineString([c, c + 14 * t])
    free = lambda z: ray.intersection(section(man, z0 + z)).distance(shapely.Point(c)) if ray.intersects(section(man, z0 + z)) else 99.0
    ref, lo, hi = free(8.0), 0.0, 8.0
    while hi - lo > 1e-3: m = (lo + hi) / 2; lo, hi = (lo, m) if free(m) < ref + 0.05 else (m, hi)
    return hi
def study(upper, lower, z0, pocket_u, pocket_l, R, span=36, step=0.5, cell=0.1, rp=16.4, full=True):
    """upper turns by phi relative to lower; phi = 0 lines the two pockets up"""
    push = section(upper, z0 + 8); wall = section(upper, z0 + 2); floor = section(lower, z0 - 0.05); edge = lower_edge(upper, z0, pocket_u)
    push = affinity.rotate(push, -pocket_u, origin=(0, 0)); wall = affinity.rotate(wall, -pocket_u, origin=(0, 0)); floor0 = affinity.rotate(floor, -pocket_l, origin=(0, 0))
    window = shapely.box(-1, -28, 32, 28); push, wall, floor0 = (shapely.make_valid(g) for g in (push, wall, floor0))
    g = np.arange(-3.2, 3.2001, cell); X, Y = np.meshgrid(rp + g, g, indexing="ij"); P = shapely.points(X, Y); n = len(g)
    dp, dw = shapely.distance(push, P), shapely.distance(wall, P); rows = []; falls = []; hang = []
    for phi in np.arange(-span, span + 1e-9, step):
        F = shapely.intersection(affinity.rotate(floor0, -phi, origin=(0, 0)), window); shapely.prepare(F)   # in the upper part's frame
        df = shapely.distance(F, P); z = np.where(df < R, np.sqrt(np.maximum(R * R - df * df, 0)), -50.0)      # height where it touches the floor or the hole's edge
        ok = (dw >= R - 0.03) & np.where(z >= edge, dp >= R - 0.03, dp ** 2 + np.maximum(edge - z, 0) ** 2 >= (R - 0.03) ** 2)
        # roll downhill from every resting place
        zz = np.where(ok, z, np.inf); start = ok & (dp >= R - 0.03) & (dw >= R - 0.03); low = zz.copy()
        for _ in range(4 * n):
            pad = np.pad(low, 1, constant_values=np.inf); m = np.min([pad[1 + a:n + 1 + a, 1 + b:n + 1 + b] for a in (-1, 0, 1) for b in (-1, 0, 1)], axis=0); new = np.where(ok & (m < zz + 0), np.minimum(low, m), low)
            if np.array_equal(new, low): break
            low = new
        frac = float((low[start] < -40).mean()) if start.any() else float("nan"); rows.append((round(float(phi), 2), round(frac, 3)))
        if frac == 1: falls.append(float(phi)); continue
        # where it hangs: lowest place it can roll to, and the friction that would jam it there if the wheel is turned back
        i, j = np.unravel_index(np.argmin(np.abs(zz - low[start].min())), zz.shape); zc = z[i, j]   # only places it can really reach
        if zc > R - 0.05: continue                                  # still lying flat on the floor
        a = np.append(np.array(shapely.shortest_line(P[i, j], F).coords[1]) - (X[i, j], Y[i, j]), -zc); b = np.append(np.array(shapely.shortest_line(P[i, j], push).coords[1]) - (X[i, j], Y[i, j]), max(edge - zc, 0))
        hang.append((round(float(phi), 2), round(float(zc), 2), round(math.tan((math.pi - math.acos(np.clip(a @ b / np.linalg.norm(a) / np.linalg.norm(b), -1, 1))) / 2), 3)))
    stiff = {m: sorted({abs(p) for p, _, f in hang if f < m}) for m in (0.2, 0.3)}
    return dict(radius=R, wall_edge_above_floor=round(edge, 2), falls_within_deg=[min(falls), max(falls)] if falls else None, starts_to_sink_deg=max((abs(h[0]) for h in hang), default=None),
                stiff_to_turn_back={f"friction {m}": ([v[0], v[-1]] if v else None) for m, v in stiff.items()}, hang=hang)
def upside_down(upper, lower, z0, pu, pl, R=8.0, rp=16.4):
    """Lantern turned over: how far can the marble's centre rise above the top of the disc whose hole it is in, before the part above stops it?
    Below 0 it is still held by the walls of its own hole. Returns the turns (relative, deg) where it could climb right through, and the highest rise elsewhere."""
    hi = section(upper, z0 + 8); lo = section(upper, z0 + 2); e = lower_edge(upper, z0, pu); open_, prof = [], []
    low_edge = next((z for z in np.arange(0.1, 2.01, 0.05) if section(upper, z0 + z).area > 0.97 * lo.area), 2.0)
    for phi in np.arange(0, 360, 1.0):
        rise = 99
        best = -99
        for dx in (-0.35, 0, 0.35):
            for dy in (-0.85, 0, 0.85):
                a = math.radians(pu + phi) + dy / rp; p = shapely.Point((rp + dx) * math.cos(a), (rp + dx) * math.sin(a)); d2, d8 = lo.distance(p), hi.distance(p)
                best = max(best, min(low_edge - math.sqrt(R * R - d2 * d2) if d2 < R else 99, e - math.sqrt(R * R - d8 * d8) if d8 < R else 99))
        if best > 90: open_.append(phi if phi < 180 else phi - 360)
        else: prof.append((phi if phi < 180 else phi - 360, round(best, 2)))
    return dict(can_go_back_up_deg=[float(min(open_)), float(max(open_))] if open_ else None, rises_above_its_hole_deg=[float(max((abs(p) for p, b in prof if b > 0), default=0))], highest_rise_beyond_45_deg=max(b for p, b in prof if abs(p) > 45), fins_above_floor=round(float(low_edge), 2))
if __name__ == "__main__":
    L = json.load(open(sys.argv[2])); bear = lambda g: 60 * g + 30; out = {}; pitch = None
    man = {n: load(n) for n in ("wheel0", "wheel1", "wheel2", "wheel3", "base", "roof")}; top = [man[f"wheel{i}"].bounding_box()[5] for i in range(4)]
    for i in range(4):
        low, zf, pl = (man[f"wheel{i + 1}"], top[i + 1], bear(L["pocket"][i + 1])) if i < 3 else (man["base"], 0.0, bear(L["exit"]))
        for R in (7.8, 8.0, 8.15):
            if i in (1, 2) and R != 8.0: continue
            r = study(man[f"wheel{i}"], low, zf, bear(L["pocket"][i]), pl, R); out[f"wheel{i}>{'wheel%d' % (i + 1) if i < 3 else 'base'} R{R}"] = r; print(f"wheel{i} > {'wheel%d' % (i + 1) if i < 3 else 'base '}", {k: v for k, v in r.items() if k != "hang"}, flush=True)
    r = study(man["roof"], man["wheel0"], top[0], bear(L["top"]), bear(L["pocket"][0]), 8.0); out["roof>wheel0"] = r; print("roof > wheel0", {k: v for k, v in r.items() if k != "hang"})
    for i in range(3): r = upside_down(man[f"wheel{i}"], man[f"wheel{i + 1}"], top[i + 1], bear(L["pocket"][i]), 0); out[f"upside down {i}"] = r; print(f"upside down, marble in wheel{i + 1}, under wheel{i}", r)
    json.dump(out, open(f"{D}/../gem.json", "w"), indent=1)
