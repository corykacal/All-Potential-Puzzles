"""Independent check of the Shape Snake hardware.

    python lab/snake-cube/shape-snake/parts_check.py [--entry puzzle.json]
        [--cube 16 18 20] [--cord 2.5 3] [--picture out.png]

The meshes and poses come from snake-mesh.js. Everything measured here uses
manifold3d, trimesh or plain arithmetic, and the cord route is rebuilt from the
lattice cells alone. All dimensions in mm.
"""
import argparse, json, math, subprocess, sys
from pathlib import Path
import numpy as np, trimesh
from manifold3d import Manifold, Mesh

HERE = Path(__file__).resolve().parent
BED, LAYER, LINE = 220, 0.2, 0.42
JS = """
const H=process.argv[1], q=JSON.parse(process.argv[2]);
const {fixture}=require(H+"/test_parts.js"), G=PuzzleGeometry;
const e=q.entry||fixture, parts=SnakeMesh.kit(e,q.params), out={entry:e,parts,pose:{}};
for (const w of ["brick","target","tray"]) out.pose[w]=SnakeMesh.pose(parts,e,q.params,w).map(p=>G.assemble(p).v);
out.plate=G.bounds(G.plate(parts).flatMap(p=>p.v)).size;
out.cord=SnakeMesh.cord(e,q.params); out.M=SnakeMesh.measure(q.params);
process.stdout.write(JSON.stringify(out));
"""
bad = []


def expect(ok, text):
    print(("  ok    " if ok else "  FAIL  ") + text)
    if not ok:
        bad.append(text)


def solid(v, f):
    return Manifold(Mesh(np.asarray(v, np.float32), np.asarray(f, np.uint32)))


def union(items):
    return Manifold.batch_boolean(items, __import__("manifold3d").OpType.Add)


def thinnest(v, f, n=3000):
    """Shortest straight-in distance from a surface sample to the far side."""
    m = trimesh.Trimesh(v, f, process=False)
    p, k = trimesh.sample.sample_surface(m, n, seed=1)
    d = -m.face_normals[k]
    a, b, c = (m.triangles[:, i] for i in range(3))
    e1, e2, best = b - a, c - a, np.full(n, np.inf)
    for lo in range(0, n, 250):
        o, r = p[lo:lo + 250, None] + 1e-4 * d[lo:lo + 250, None], d[lo:lo + 250, None]
        h = np.cross(r, e2[None]); det = (e1[None] * h).sum(2)
        with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
            s = o - a[None]; u = (s * h).sum(2) / det
            q = np.cross(s, e1[None]); w = (r * q).sum(2) / det; t = (e2[None] * q).sum(2) / det
            t[~((np.abs(det) > 1e-12) & (u >= -1e-9) & (w >= -1e-9) & (u + w <= 1 + 1e-9) & (t > 1e-3))] = np.inf
        best[lo:lo + 250] = t.min(1)
    return float(best.min())


def overhang(v, f):
    """Steepest sloping ceiling, and the widest flat one, off the bed."""
    m = trimesh.Trimesh(v, f, process=False)
    nz, z = m.face_normals[:, 2], m.triangles[:, :, 2].max(1)
    off = z > 1e-3
    flat = off & (nz < -0.9999)
    slope = off & (nz < -1e-6) & ~flat
    steep = math.degrees(math.asin(min(1, float((-nz[slope]).max())))) if slope.any() else 0
    # A flat ceiling's bridge span is the least width of each joined patch.
    span = 0
    if flat.any():
        ids = np.flatnonzero(flat)
        for g in trimesh.graph.connected_components(
                [e for e in m.face_adjacency if flat[e].all()], nodes=ids):
            xy = m.triangles[g][:, :, :2]
            # the patch is a ribbon: area over centreline length
            area = m.area_faces[g].sum()
            big = np.ptp(xy.reshape(-1, 2), 0).max()
            span = max(span, float(area / max(big, 1e-9)))
    return steep, span, float(m.area_faces[flat].sum())


def route(cells, pitch, mid, zero, half):
    """Cord centreline from lattice cells alone: lines, and arcs about the
    edge shared by a corner cube's two used faces."""
    P = [(np.array(c, float) - mid) * pitch + zero for c in cells]
    out = []
    for i, c in enumerate(P):
        a = None if i == 0 else (P[i - 1] - c) / pitch
        b = None if i == len(P) - 1 else (P[i + 1] - c) / pitch
        if a is None:
            out += [c + b * t for t in np.linspace(0, half, 8)]
        elif b is None:
            out += [c + a * t for t in np.linspace(half, 0, 8)]
        elif abs(a @ b) > 0.5:
            out += [c + a * half, c, c + b * half]
        else:
            e = c + (a + b) * half
            out += [e - half * (b * math.cos(t) + a * math.sin(t)) for t in np.linspace(0, math.pi / 2, 13)]
    return np.array(out)


def rope(path, d):
    path = [p for i, p in enumerate(path) if i == 0 or np.linalg.norm(p - path[i - 1]) > 1e-6]
    ball = [Manifold.sphere(d / 2, 24).translate([float(x) for x in p]) for p in path]
    return union([Manifold.batch_hull([a, b]) for a, b in zip(ball, ball[1:])])


def check(entry, params, out_png=None):
    q = json.dumps({"entry": entry, "params": params})
    D = json.loads(subprocess.run(["node", "-e", JS, str(HERE), q], check=True, capture_output=True, text=True).stdout)
    M, parts, turns = D["M"], D["parts"], D["entry"]["turns"]
    side, half, pitch, cord = M["side"], M["half"], M["pitch"], M["cord"]
    print(f"\n{pitch} mm spacing, {cord} mm cord, cube side {side}")
    kinds, grams, seconds = {}, 0, 0
    for p in parts:
        t = p["name"].rstrip("0123456789 ")
        kinds.setdefault(t, [p, 0])[1] += 1
    for t, (p, n) in kinds.items():
        v, f = np.array(p["v"]), np.array(p["f"])
        m, s = trimesh.Trimesh(v, f, process=False), solid(v, f)
        vol, area = s.volume(), s.surface_area()
        expect(m.is_watertight and m.is_winding_consistent and m.volume > 0 and s.status().name == "NoError"
               and abs(vol - m.volume) < 0.01 and s.decompose().__len__() == 1,
               f"{t} x{n}: closed, one piece, {vol / 1000:.2f} cm3")
        expect(m.face_adjacency_angles.max() < math.radians(150), f"{t}: no folded triangles")
        wall = thinnest(v, f)
        expect(wall > (1.5 if t == "Goal tray" else 2.2), f"{t}: thinnest wall {wall:.2f}")
        steep, span, flat = overhang(v, f)
        expect(steep < 45.6 and span < 2, f"{t}: steepest ceiling {steep:.1f} deg from vertical, widest bridge {span:.2f}")
        # Three walls and five skins as solid, 15 percent infill inside.
        skin = min(vol, area * 1.1)
        used = skin + 0.15 * (vol - skin)
        grams += n * used * 1.24 / 1000
        layers = p["size"][2] / LAYER
        # 45 to 80 mm/s average on small parts, plus a travel and a seam per layer.
        seconds += n * (used / (LINE * LAYER * 60) + layers * 0.8)
    expect(max(D["plate"][:2]) <= BED - 8, f"one plate {D['plate'][0]:.0f} x {D['plate'][1]:.0f} on a {BED} bed")
    print(f"        about {grams:.0f} g PLA at 15% infill, very roughly {seconds / 3600 * .8:.0f} to {seconds / 3600 * 1.4:.0f} h")

    for which in ("brick", "target", "tray"):
        cells = [[x, z, -y] if which == "tray" else [x, y, z] for x, y, z in D["entry"]["brick" if which == "brick" else "target"]]
        have = [solid(D["pose"][which][i], p["f"]) for i, p in enumerate(parts) if i < 36 or which == "tray"]
        whole = union(have)
        over = sum(s.volume() for s in have) - whole.volume()
        box = np.array(union(have[:36]).bounding_box()).reshape(2, 3)
        want = np.ptp(np.array(cells), 0) * pitch + side
        expect(abs(over) < 0.02 * len(have) / 36 and np.allclose(np.ptp(box, 0), want, atol=1e-3),
               f"{which}: {len(have)} solids, overlap {abs(over):.4f} mm3, cubes span {' x '.join(f'{x:.1f}' for x in np.ptp(box, 0))}")
        c = np.array(cells, float)
        mid, zero = (c.min(0) + c.max(0)) / 2, (box[0] + box[1]) / 2
        line = route(cells, pitch, mid, zero, half)
        hit = (rope(line, cord) ^ whole).volume()
        expect(hit < 1e-6, f"{which}: a {cord} mm cord runs clear through all 36 cubes (hit {hit:.4f} mm3)")
        if which == "brick":
            snug = [d for d in (cord + .6, cord + 1.1, cord + 1.3) if (rope(line[8:-8], d) ^ whole).volume() < 1e-6]
            expect(len(snug) == 2, f"bore of the 34 inner cubes passes {max(snug):.1f} and stops {cord + 1.3:.1f}")
            # Negative control: turn one corner cube a quarter about its own Z.
            i = turns.index("C"); p = zero + (c[i] - mid) * pitch
            twist = have[i].translate([float(-x) for x in p]).rotate([90, 0, 0] if abs(c[i + 1][0] - c[i][0]) < .5 else [0, 90, 0]).translate([float(x) for x in p])
            expect((rope(line, cord) ^ twist).volume() > 1, "control: one cube turned the wrong way blocks the cord")

    # Knot: modelled as a ball of 2.5 cord diameters against the seat.
    v, f = np.array(kinds["End"][0]["v"]) - half, kinds["End"][0]["f"]
    e, k = solid(v, f), 2.5 * cord
    seat = M["pocket"] - k / 2
    way = Manifold.batch_hull([Manifold.sphere(k / 2, 48).translate([x, 0, z]) for x, z in ((seat - .05, 0), (seat - .05, half + k))])
    expect((way ^ e).volume() < 1e-6, f"a {k:.1f} mm knot drops into the pocket and seats")
    out = Manifold.batch_hull([Manifold.sphere(k / 2, 48).translate([x, 0, 0]) for x in (seat, half + k)])
    expect((out ^ e).volume() > 20, f"the same knot cannot pull through the {2 * M['knot']:.1f} mm bore")
    expect(half - k / 2 > 1.5, f"knot sits {half - k / 2:.1f} below the open face")

    worst = 5 * (side + .1)
    expect(worst <= 5 * pitch, f"five cubes each 0.1 oversize span {worst:.1f}, grid {5 * pitch}")
    expect(5 * (side + .2) < 5 * pitch + .6, f"five cubes each 0.2 oversize still drop in the {5 * pitch + .6:.1f} tray")
    expect(abs(side / LAYER - round(side / LAYER)) < 1e-6, f"cube is {side / LAYER:.0f} whole {LAYER} layers high")
    C = D["cord"]
    print(f"  cord  route {C['path']:.0f}, slack length {C['relaxed']:.0f} at {C['stretch']} x stretch, cut {C['cut']}; "
          f"marks {', '.join(str(m['at']) for m in C['marks'])}")
    # Cord tension that stops n cubes held level from drooping open at a joint.
    g = (grams - 15) / 36
    print("  feel  tension to hold a level row: " + ", ".join(f"{n} cubes {g * 9.81e-3 * n * n * pitch / side:.1f} N" for n in (4, 6, 8, 10))
          + f"; friction per corner x{math.exp(.25 * math.pi / 2):.2f} at mu 0.25")
    each = C["path"] / 36
    print("        pulling a joint open one whole cube stretches the cord to "
          + ", ".join(f"{C['stretch'] * (1 + side / (n * each)):.2f} x if {n} cubes share it" for n in (2, 4, 8)))
    if out_png:
        draw(kinds, half, cord, D, out_png)


def picture(shown, eye, up=(0, 0, 1), size=560, zoom=1.0):
    """Small z-buffer renderer, so no display or GPU is needed."""
    eye = np.array(eye, float); eye /= np.linalg.norm(eye)
    right = np.cross(up, eye); right /= np.linalg.norm(right)
    R = np.array([right, np.cross(eye, right), eye])
    tri, col = [], []
    for s, c in shown:
        m = s.to_mesh(); T = np.asarray(m.vert_properties)[:, :3][np.asarray(m.tri_verts)]
        n = np.cross(T[:, 1] - T[:, 0], T[:, 2] - T[:, 0]); n /= np.maximum(np.linalg.norm(n, axis=1), 1e-12)[:, None]
        lit = .42 + .5 * np.clip(n @ R.T @ np.array([-.45, .6, .66]), 0, 1) + .1 * (n @ R.T)[:, 0]
        tri.append(T @ R.T); col.append(np.clip(lit, .2, 1)[:, None] * np.array(c, float))
    T, C = np.concatenate(tri), np.concatenate(col)
    lo, hi = T.reshape(-1, 3).min(0), T.reshape(-1, 3).max(0)
    k = zoom * .9 * size / max(hi[:2] - lo[:2]); mid = (lo + hi) / 2
    P = np.c_[(T.reshape(-1, 3)[:, :2] - mid[:2]) * [k, -k] + size / 2, T.reshape(-1, 3)[:, 2]].reshape(-1, 3, 3)
    img, deep = np.full((size, size, 3), 250.), np.full((size, size), -np.inf)
    for (a, b, c), colour in zip(P, C):
        x0, y0 = np.floor(np.minimum(np.minimum(a, b), c)[:2]).astype(int).clip(0, size - 1)
        x1, y1 = np.ceil(np.maximum(np.maximum(a, b), c)[:2]).astype(int).clip(0, size - 1)
        den = (b[1] - c[1]) * (a[0] - c[0]) + (c[0] - b[0]) * (a[1] - c[1])
        if abs(den) < 1e-9: continue
        X, Y = np.meshgrid(np.arange(x0, x1 + 1), np.arange(y0, y1 + 1))
        u = ((b[1] - c[1]) * (X - c[0]) + (c[0] - b[0]) * (Y - c[1])) / den
        w = ((c[1] - a[1]) * (X - c[0]) + (a[0] - c[0]) * (Y - c[1])) / den
        z = u * a[2] + w * b[2] + (1 - u - w) * c[2]
        box = np.s_[y0:y1 + 1, x0:x1 + 1]
        win = (u >= -1e-6) & (w >= -1e-6) & (u + w <= 1 + 1e-6) & (z > deep[box])
        deep[box][win] = z[win]; img[box][win] = colour
    return img.astype(np.uint8)


def draw(kinds, half, cord, D, name):
    from PIL import Image
    gold, blue, pale, grey = (238, 170, 61), (59, 108, 145), (246, 205, 135), (150, 165, 178)
    arc = [np.array([half - half * math.sin(t), half - half * math.cos(t), 0]) for t in np.linspace(0, math.pi / 2, 20)]
    setup = {"Straight": ((0, 1, 0), [[0, 0, -half], [0, 0, half]], (.35, -1, .5)),
             "Corner": ((0, 0, -1), arc, (.5, .35, 1)),
             "End": ((0, 1, 0), [[half, 0, 0], [0, 0, 0]], (.35, -1, .5))}
    top, low = [], []
    for t, (cut, path, eye) in setup.items():
        s = solid(np.array(kinds[t][0]["v"]) - half, kinds[t][0]["f"])
        top.append(picture([(s, gold)], (1, .8, .8)))
        inside = [(s.trim_by_plane(cut, 0), gold), (rope(np.array(path, float), cord), blue)]
        if t == "End":
            inside.append((Manifold.sphere(1.25 * cord, 32).translate([D["M"]["pocket"] - 1.25 * cord, 0, 0]), blue))
        low.append(picture(inside, eye))
    poses = []
    for which, eye in (("brick", (.8, -1, .7)), ("target", (.35, -1, .3)), ("tray", (.25, -.7, 1))):
        poses.append(picture([(solid(D["pose"][which][i], p["f"]), grey if i == 36 else (gold, pale)[i % 2])
                              for i, p in enumerate(D["parts"]) if i < 36 or which == "tray"], eye))
    Image.fromarray(np.vstack([np.hstack(r) for r in (top, low, poses)])).save(name)


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--entry"); a.add_argument("--picture")
    a.add_argument("--cube", type=int, nargs="+", default=[16, 18, 20])
    a.add_argument("--cord", type=float, nargs="+", default=[2.5, 3])
    o = a.parse_args()
    entry = json.loads(Path(o.entry).read_text()) if o.entry else None
    for cube in o.cube:
        for cord in o.cord:
            check(entry, {"cube": cube, "cord": cord}, o.picture if (cube, cord) == (o.cube[0], o.cord[-1]) else None)
    print("\n" + (f"{len(bad)} FAILED" if bad else "all digital checks passed"))
    sys.exit(bool(bad))
