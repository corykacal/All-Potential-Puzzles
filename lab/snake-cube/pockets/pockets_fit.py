#!/usr/bin/env python3
"""Independent fit check for the Pockets solids.

Everything is measured on the exported triangles. Pegs, pockets, slits and
bumps are found by slicing the meshes, motion is swept with manifold3d, and the
springs are bent with a small finite element model. The outline library is not
read. Nothing here replaces a print: see the last lines of the output.

  python pockets_fit.py [--pitch 40] [--clearance .4] [--quick]
"""
import argparse, json, math, subprocess, sys
from pathlib import Path
import numpy as np
import manifold3d as mf
import shapely
from shapely.geometry import Point, Polygon
from shapely.ops import unary_union
from scipy.ndimage import distance_transform_edt, map_coordinates
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.spatial import cKDTree

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
NAMES = ["star", "disc", "square", "plus", "clover", "spark"]
FILES = [str(ROOT / "docs/geometry.js"), str(ROOT / "docs/core.js"), str(HERE / "pockets-shapes.js"), str(HERE / "pockets-mesh.js")]
JS = """for (const f of %s) require(f);
const [layout,p]=JSON.parse(require('fs').readFileSync(0,'utf8')), G=PuzzleGeometry, K=PocketsMesh.kit(layout,p), C=PocketsMesh.coupon(p);
const put=k=>k.map(q=>({n:q.name,v:G.assemble(q).v,f:q.f,s:q.size}));
console.log(JSON.stringify({p:PocketsMesh.measure(p),kit:put(K),coupon:put(C),plate:G.bounds(G.plate(K).flatMap(q=>q.v)).size,small:G.bounds(G.plate(C).flatMap(q=>q.v)).size}));"""
# Turn that brings the face with each shape down.
DOWN = [(0, 0, 0), (180, 0, 0), (-90, 0, 0), (90, 0, 0), (0, 90, 0), (0, -90, 0)]
DIRS = {"E": (1, 0), "N": (0, 1), "W": (-1, 0), "S": (0, -1)}
E_MPA, NU, MU, RHO = 2600., .35, .3, 1.24e-3  # printed PLA along the lines, friction PLA on PLA, g/mm3


def solid(part, shift):
    m = mf.Manifold(mf.Mesh((np.array(part["v"]) + shift).astype(np.float32), np.array(part["f"], np.uint32)))
    assert m.status() == mf.Error.NoError and m.volume() > 0, (part["n"], m.status())
    return m


def area(m, z):
    """Cross section as one shapely shape."""
    loops = [Polygon(l) for l in m.slice(z).to_polygons() if len(l) > 2]
    out = unary_union([l.buffer(0) for l in loops if l.exterior.is_ccw])
    return out - unary_union([l.buffer(0) for l in loops if not l.exterior.is_ccw])


def bite(a, b):
    return max(0., (a ^ b).volume())


# ---- which peg passes through which pocket -----------------------------------
L, ST = 24., .05


def sdf(shape):
    ax = np.arange(-L, L + ST / 2, ST)
    X, Y = np.meshgrid(ax, ax, indexing="ij")
    inside = shapely.contains_xy(shape, X, Y)
    return (distance_transform_edt(~inside) - distance_transform_edt(inside)) * ST


def overhang(field, pts, shifts):
    q = (pts[None] + shifts[:, None] + L) / ST
    return map_coordinates(field, [q[..., 0].ravel(), q[..., 1].ravel()], order=1, mode="nearest").reshape(len(shifts), -1).max(1)


def rim(shape, step=.4):
    g = Polygon(shape.exterior).buffer(.55).buffer(-.55).exterior  # slits closed
    return np.array([g.interpolate(d).coords[0] for d in np.arange(0, g.length, step)])


def spin(p, deg):
    c, s = math.cos(math.radians(deg)), math.sin(math.radians(deg))
    return p @ np.array([[c, s], [-s, c]])


def block(field, pts):
    """Least overhang of the peg past the pocket wall over every turn and shift."""
    best = (9, 0)
    for deg in range(0, 90, 2):
        q, c, r, st = spin(pts, deg), np.zeros((1, 2)), 5, 1.
        while st > .02:
            g = np.arange(-r, r + 1e-9, st)
            cc = (c[:, None] + np.array(np.meshgrid(g, g)).reshape(2, -1).T[None]).reshape(-1, 2)
            v = overhang(field, q, cc)
            c, r, st = cc[np.argsort(v)[:3]], st * 1.5, st / 3
        best = min(best, (v.min(), deg))
    return best


def perch(field, pts, p):
    """Lowest rest of a flat face on the rim points that miss the pocket: height of its highest edge."""
    half = p["pitch"] / 2 - p["rail"] - p["slack"]
    A = [[-1, -x, -y] for (x, y), o in zip(pts, map_coordinates(field, (pts.T + L) / ST, order=1)) if o > .02]
    b = [-(p["peg"] - p["mouth"])] * len(A)  # the worst case sinks into the mouth chamfer
    for x in (-half, half):
        for y in (-half, half):
            A.append([-1, -x, -y]); b.append(0)
    z, a, c = linprog([1, 0, 0], A, b, bounds=[(0, 9), (-1, 1), (-1, 1)]).x
    return z + half * (abs(a) + abs(c))


# ---- motion ------------------------------------------------------------------
def tipped(m, side, d, psi):
    """Something resting over the origin cell, still psi degrees short of landing after a roll in direction d."""
    dx, dy = DIRS[d]
    h = np.array([-dx * side / 2, -dy * side / 2, 0])
    R = {"E": (0, -psi, 0), "W": (0, psi, 0), "N": (psi, 0, 0), "S": (-psi, 0, 0)}[d]
    return m.translate(-h).rotate(R).translate(h)


def untip(v, side, d, psi):
    """Points on the board as seen from the cube at that moment."""
    dx, dy = DIRS[d]
    h = np.array([-dx * side / 2, -dy * side / 2, 0]); a = math.radians(psi); c, s = math.cos(a), math.sin(a)
    u = v - h; along = u[:, 0] * dx + u[:, 1] * dy; z = u[:, 2]
    na, nz = c * along + s * z, c * z - s * along
    return h + np.stack([u[:, 0] + (na - along) * dx, u[:, 1] + (na - along) * dy, nz], 1)


# ---- springs: plane stress on a pixel grid -----------------------------------
def element(b):
    D = E_MPA / (1 - NU**2) * np.array([[1, NU, 0], [NU, 1, 0], [0, 0, (1 - NU) / 2]]); g = 1 / math.sqrt(3)
    Kuu, Kua, Kaa = np.zeros((8, 8)), np.zeros((8, 4)), np.zeros((4, 4))
    for x in (-g, g):
        for y in (-g, g):
            dN = np.array([[y - 1, 1 - y, 1 + y, -1 - y], [x - 1, -1 - x, 1 + x, 1 - x]]) / 2
            B = np.zeros((3, 8)); B[0, ::2] = B[2, 1::2] = dN[0]; B[1, 1::2] = B[2, ::2] = dN[1]
            H = np.zeros((3, 4)); H[0, 0] = H[2, 2] = -4 * x; H[2, 1] = H[1, 3] = -4 * y  # bending modes
            Kuu += B.T @ D @ B / 4; Kua += B.T @ D @ H / 4; Kaa += H.T @ D @ H / 4
    return (Kuu - Kua @ np.linalg.solve(Kaa, Kua.T)) * b


def bend(shape, loads, b, h=.1):
    """Mean give of the loaded points along unit loads (mm/N), and the peak strain per newton."""
    x0, y0, x1, y1 = shape.bounds; nx, ny = int((x1 - x0) / h) + 2, int((y1 - y0) / h) + 2
    sub = (np.arange(4) + .5) / 4
    X, Y = (o + h * (np.arange(n)[:, None] + sub).ravel() for o, n in ((x0 - h / 2, nx), (y0 - h / 2, ny)))
    rho = shapely.contains_xy(shape, *np.meshgrid(X, Y, indexing="ij")).reshape(nx, 4, ny, 4).mean((1, 3))
    el = np.argwhere(rho > .12); i, j = el.T; r = rho[i, j]; n = ny + 1
    dof = np.stack([2 * q + k for q in (i * n + j, (i + 1) * n + j, (i + 1) * n + j + 1, i * n + j + 1) for k in (0, 1)], 1)
    used = np.unique(dof); loc = np.zeros(2 * (nx + 1) * n, int); loc[used] = np.arange(len(used)); d = loc[dof]
    V = (r[:, None, None] * element(b)[None]).ravel()
    K = coo_matrix((V, (np.repeat(d, 8, 1).ravel(), np.tile(d, (1, 8)).ravel())), shape=(len(used),) * 2).tocsc()
    co = np.stack([x0 - h / 2 + h * (used // 2 // n), y0 - h / 2 + h * (used // 2 % n)], 1)
    f, picks = np.zeros(len(used)), []
    for p, u in loads:
        near = np.where(np.hypot(*(co - p).T) < .45)[0]
        for a in (0, 1):
            m = near[used[near] % 2 == a]; f[m] += u[a] / len(m); picks.append((m, u[a]))
    free = np.hypot(*co.T) > 3; x = np.zeros(len(used)); x[free] = spsolve(K[free][:, free], f[free])
    U = x[d]
    ex = (U[:, 2] + U[:, 4] - U[:, 0] - U[:, 6]) / 2 / h; ey = (U[:, 5] + U[:, 7] - U[:, 1] - U[:, 3]) / 2 / h
    g = (U[:, 4] + U[:, 6] - U[:, 0] - U[:, 2] + U[:, 3] + U[:, 5] - U[:, 1] - U[:, 7]) / 2 / h
    e = np.abs(ex + ey) / 2 + np.hypot((ex - ey) / 2, g / 2)
    return sum(x[m].mean() * w for m, w in picks) / len(loads), e[r > .99].max()


def springs(pegs, foot, p, bad):
    T = p["peg"]
    print("\n2. Springs, from the slits and bumps in the mesh (E %.0f MPa, friction %.1f):" % (E_MPA, MU))
    wall, peak = p["clearance"], []
    print("           k N/mm | push and hold N, strain %, for fit as drawn / 0.15 tight and beam 0.15 thick / 0.15 loose and thin")
    for i, n in enumerate(NAMES):
        ext = Polygon(foot[i].exterior); out = area(pegs[i], T / 2) - ext.buffer(.02)
        tabs = [q for q in getattr(out, "geoms", [out]) if q.area > .2]
        assert len(tabs) == 4, (n, len(tabs))
        loads, reach = [], []
        for q in tabs:
            pts = np.array(q.exterior.coords); dist = np.array([ext.distance(Point(x)) for x in pts]); tip = pts[dist > dist.max() - .03].mean(0)
            near = np.array(ext.exterior.interpolate(ext.exterior.project(Point(tip))).coords[0]); u = tip - near
            loads.append((near - .1 * u / np.hypot(*u), -u / np.hypot(*u))); reach.append(dist.max())
        slope = math.atan(p["bump"] / p["flank"]); axial = (math.tan(slope) + MU) / (1 - MU * math.tan(slope))
        text, ks = "", []
        for grow, gap in ((0, wall), (.075, wall - .15), (-.075, wall + .15)):
            give, strain = bend(ext.buffer(grow), loads, .9 * T); k = 1 / give; D = max(reach) - gap
            text += f" | {4 * k * D * axial:5.2f} {130 * strain * k * D:4.2f}"; ks.append((4 * k * D * axial, 130 * strain * k * D))
            if not ks[1:]: k0 = k
        peak.append(ks); print(f"  {n:>7} {k0:7.2f} {text}")
    push, hold, strain = max(k[1][0] for k in peak), min(k[2][0] for k in peak), max(k[1][1] for k in peak)
    nominal = [k[0][0] for k in peak]; grams = [m.volume() * RHO for m in pegs]
    print(f"  as drawn {min(nominal):.1f} to {max(nominal):.1f} N for all four bumps at once, in or out. Worst push {push:.1f} N, worst hold {hold:.2f} N = {hold / (max(grams) * 9.81e-3):.0f} x peg weight, worst strain {strain:.2f} %")
    lever = max(nominal) / 4 * 2  # nail at one rim, far rim as hinge: near bump at full arm, two at half, far one at none
    print(f"  nail at one rim lifts against about {lever:.1f} N, because the far rim is the hinge")
    if push > 9 or hold < 1 or strain > 1: bad.append("spring out of range")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pitch", type=float, default=40); ap.add_argument("--clearance", type=float, default=.4)
    ap.add_argument("--quick", action="store_true", help="skip the motion sweep")
    a = ap.parse_args(); bad = []
    layout = dict(side=4, cells="1..#2..30...#4.5")
    prm = {"pitch": a.pitch, "clearance": a.clearance, "posts": 4}
    d = json.loads(subprocess.run(["node", "-e", JS % json.dumps(FILES)], input=json.dumps([layout, prm]), capture_output=True, text=True, check=True).stdout)
    p = d["p"]; s, T = p["pitch"], p["peg"]
    print("params", {k: round(v, 3) for k, v in p.items()})
    kit = {q["n"]: q for q in d["kit"]}
    at = lambda x, y: np.array([(x + .5 - 2) * s, (y + .5 - 2) * s, p["base"]])
    spot = {c: (i % 4, 3 - i // 4) for i, c in enumerate(layout["cells"])}
    board = solid(kit["Board"], -at(1, 1))  # an inner cell is the origin, its floor is z=0
    cube0 = solid(kit["Cube"], -at(*spot["0"])).translate((0, 0, -s / 2))
    cubes = [cube0.rotate(r).translate((0, 0, s / 2)) for r in DOWN]
    pegs = [next(solid(q, -np.array(q["v"]).min(0) * [0, 0, 1] - at(*spot[str(i)]) * [1, 1, 0]) for n, q in kit.items() if n.endswith(" peg") and list(kit).index(n) == i + 2) for i in range(6)]
    post = solid(kit["Post 1"], -at(3, 3))

    foot = [area(m, .6) for m in pegs]  # full rim, below the bumps and nicks
    body = [m ^ mf.Manifold.extrude(mf.CrossSection([np.array(shapely.geometry.polygon.orient(Polygon(g.exterior)).exterior.coords)[:-1]]), T) for m, g in zip(pegs, foot)]
    assert all(.95 * m.volume() < b.volume() < m.volume() for m, b in zip(pegs, body))  # the same pegs without their bumps
    hole = []
    for m in cubes:
        g = Polygon([(-s / 2, -s / 2), (s / 2, -s / 2), (s / 2, s / 2), (-s / 2, s / 2)]) - area(m, 1.)
        hole.append(max(getattr(g, "geoms", [g]), key=lambda q: q.contains(Point(0, 0))))
    fields = [sdf(Polygon(h.exterior)) for h in hole]
    rims = [rim(f) for f in foot]
    print("\n1. Overhang in mm of a peg (row) past a pocket with its scoop (column), best turn and shift:")
    print("        " + "".join(f"{n:>8}" for n in NAMES)); low = (9,)
    for i, n in enumerate(NAMES):
        row = [block(fields[j], rims[i]) if i != j else None for j in range(6)]
        for j, v in enumerate(row):
            if v: low = min(low, (v[0], n, NAMES[j]))
        print(f"{n:>8}" + "".join("      ok" if v is None else f"{v[0]:8.2f}" for v in row))
    back = max(overhang(f, r * [1, -1], np.zeros((1, 2)))[0] for f, r in zip(fields, rims))
    print(f"  tightest refusal: {low[1]} peg on {low[2]} pocket, {low[0]:.2f} mm. A peg turned over enters its own pocket with {-back:.2f} mm to spare")
    if back > -.3: bad.append("a peg has a wrong side up")
    if low[0] < .4: bad.append("a wrong peg could be forced in")
    g = np.arange(-1, 1.1, .5)
    edge = min((perch(fields[j], rims[i] + [x, y], p), NAMES[i], NAMES[j]) for i in range(6) for j in range(6) if i != j for x in g for y in g)
    print(f"  a wrong face leaves a gap of at least {edge[0]:.1f} mm at its high edge ({edge[1]} under {edge[2]})")

    springs(pegs, foot, p, bad)

    print("\n3. Seated: peg lifted %.1f mm by its bumps, flush inside the face" % p["seat"])
    for i, n in enumerate(NAMES):
        for q in range(4):
            v = bite(pegs[i].rotate((0, 0, 90 * q)).translate((0, 0, p["seat"])), cubes[i])
            if v > .05: bad.append(f"{n} does not seat"); print("  ", n, q, f"{v:.3f} mm3")
    worst = 0
    for i in range(6):
        full = cubes[i] + pegs[i].translate((0, 0, p["seat"]))
        for m in (cubes[i], full):
            for x in (-.2, 0, .2):
                for y in (-.2, 0, .2): worst = max(worst, bite(m.translate((x, y, .002)), board))
    print(f"  empty pocket and filled face stand flat over the nub, anywhere in the rail play: overlap {worst:.5f} mm3")
    if worst > 1e-3: bad.append("a face does not sit flat")
    loose = [bite(m.translate((x, y, .002)), board) for m in pegs + [post] for x in (-.12, .12) for y in (-.12, .12)]
    print(f"  pegs and posts drop over the nub with 0.12 mm to spare each way: overlap {max(loose):.5f} mm3")
    if max(loose) > 1e-3: bad.append("a peg or post jams on the nub")
    turn = move = 0  # how far a loose peg can stray on its nub
    while bite(pegs[1].rotate((0, 0, turn + .1)).translate((0, 0, .002)), board) < 1e-4 and turn < 45: turn += .1
    while bite(pegs[1].translate((move + .01, 0, .002)), board) < 1e-4 and move < 2: move += .01
    far = (-9, "")
    for i, n in enumerate(NAMES):
        mouth = max(getattr(g := Polygon([(-s, -s), (s, -s), (s, s), (-s, s)]) - area(cubes[i], .02), "geoms", [g]), key=lambda q: q.contains(Point(0, 0)))
        top = rim(area(pegs[i], T - .02)); ring = (move + p["slack"]) * np.array([[math.cos(t), math.sin(t)] for t in np.arange(0, 6.3, .2)])
        far = max(far, *((overhang(sdf(Polygon(mouth.exterior)), spin(top, f), ring).max(), n) for f in (-turn, turn)))
    print(f"  a loose peg can turn {turn:.1f} degrees and slide {move:.2f} mm on its nub. With the cube {p['slack']:.2f} mm off as well, its top still meets the mouth of its pocket with {-far[0]:.2f} mm to spare ({far[1]})")
    if far[0] > 0: bad.append("a stray peg can miss its pocket")
    if a.quick: return printing(d, kit, cube0, fields, p, bad)

    print("\n4. Rolling onto the right peg from four sides, half-degree steps")
    steps = np.r_[np.arange(0, 24, .5), np.arange(24, 91, 3)]
    for i, n in enumerate(NAMES):
        w, play, flex = 0, 9, 0
        v = np.array(pegs[i].to_mesh().vert_properties)[:, :3]; outer = Polygon(foot[i].exterior)
        v = v[(v[:, 2] > .8) & (v[:, 2] < 3.2)]; v = v[~shapely.contains_xy(outer.buffer(.05), v[:, 0], v[:, 1])]  # the bumps
        zs = np.arange(.05, 4.66, .1); cut = [Polygon([(-s, -s), (s, -s), (s, s), (-s, s)]) - area(cubes[i], z) for z in zs]
        for k in DIRS:
            for psi in steps:
                c = tipped(cubes[i], s, k, psi); w = max(w, bite(c, body[i].translate((0, 0, .001))), bite(c, board.translate((0, 0, -.002))))
                if psi <= 15:
                    u = untip(v, s, k, psi); ok = (u[:, 2] > 0) & (u[:, 2] < 4.65)
                    for q in u[ok]: flex = max(flex, cut[int(round((q[2] - .05) / .1))].distance(Point(q[:2])))
            for psi in range(0, 15):
                c = tipped(cubes[i], s, k, psi)
                for x, y in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    g = 0
                    while g < .6 and bite(c, body[i].translate((x * (g + .05), y * (g + .05), .001))) < 1e-4: g += .05
                    play = min(play, g)
        print(f"  {n:>7}: overlap of stiff parts {w:.5f} mm3, spare sideways {play:.2f} mm at the worst angle (the peg can yield {move:.2f}), bumps pushed in {flex:.2f} mm at most")
        if w > 1e-3 or play + move < p["slack"]: bad.append(f"{n} collides while tipping")
        if flex > .6: bad.append(f"{n} bump is pushed in too far")

    print("\n5. Posts")
    w = bite(post, board.translate((0, 0, -.002)))
    for dx, dy in DIRS.values():  # the cube rolls past on the next lane, both ways
        for k in DIRS:
            if (DIRS[k][0] * dx, DIRS[k][1] * dy) == (0, 0):
                for psi in range(0, 91, 3): w = max(w, bite(tipped(cubes[0], s, k, psi).translate((dx * s, dy * s, 0)), post))
    face = min(psi for psi in range(0, 90) if bite(tipped(cubes[0], s, "E", 90 - psi).translate((0, 0, 0)), post) > 1e-4)
    print(f"  overlap with its cell or with a cube rolling past {w:.5f} mm3. A cube rolled at a post stops after {face} degrees")
    if w > 1e-3: bad.append("a post is in the way of a legal roll")
    # Where the first contact pushes: the force line must meet the floor inside the foot, or the post tips.
    hit = tipped(cubes[0], s, "E", 90 - face) ^ post; b = hit.bounding_box(); z = (b[2] + b[5]) / 2; x = s / 2 + (b[0] + b[3]) / 2
    th = math.radians(face); land = x + z / math.tan(th); rimx = s / 2 + post.bounding_box()[3]
    print(f"  it touches {z:.1f} mm up and pushes toward a point {land:.1f} mm from the hinge, inside the foot edge at {rimx:.1f} mm: {'stands' if land < rimx else 'could tip'}")
    if land >= rimx: bad.append("a post tips when bumped")
    print(f"  foot {post.bounding_box()[3] * 2:.1f} mm wide, widest pocket mouth {max(max(h.bounds[2] - h.bounds[0], h.bounds[3] - h.bounds[1]) for h in hole):.1f} mm")

    printing(d, kit, cube0, fields, p, bad)


def printing(d, kit, cube0, fields, p, bad):
    s, T = p["pitch"], p["peg"]
    print("\n6. Printing")
    span = [2 * -f.min() for f in fields]
    for q, u in zip(NAMES, span): print(f"  {q:>7} pocket roof if it faces the bed: bridge {u:.1f} mm" + ("  <- as plated" if q == "star" else ""))
    v = np.array(cube0.to_mesh().vert_properties)[:, :3]; h = s / 2; r = h - p["rail"] - p["slack"] + .01
    rooms = [v[(d * v[:, k] > h - p["depth"] - .01) & (np.abs(v[:, (k + 1) % 3]) < r) & (np.abs(v[:, (k + 2) % 3]) < r) & (d * v[:, k] < h - .01)] for k in range(3) for d in (1, -1)]
    thin = min(cKDTree(rooms[a]).query(rooms[b])[0].min() for a in range(6) for b in range(a) if a // 2 != b // 2)
    print(f"  pocket depth leaves {p['depth'] - T - p['seat']:.1f} mm for sag, thinnest wall between two pockets {thin:.1f} mm")
    if thin < 1.2: bad.append("a wall in the cube is too thin")
    fill = lambda m, name: m.volume() * RHO * (1 if "peg" in name.lower() else .42 if "ube" in name or "slab" in name else .9 if "oard" in name or "cells" in name else .5)
    total = 0
    for n, q in kit.items():
        m = solid(q, np.zeros(3)); w = fill(m, n); total += w
        print(f"  {n:>14}: {m.volume() / 1000:6.1f} cm3, about {w:5.1f} g")
    print(f"  kit about {total:.0f} g on a {d['plate'][0]:.0f} x {d['plate'][1]:.0f} mm plate; coupon {sum(fill(solid(q, np.zeros(3)), q['n']) for q in d['coupon']):.0f} g on {d['small'][0]:.0f} x {d['small'][1]:.0f} mm")
    finish(bad)


def finish(bad):
    print("\n" + ("FAIL: " + "; ".join(bad) if bad else "PASS. Not checked by computer: real friction, wear, sag, how the click feels."))
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
