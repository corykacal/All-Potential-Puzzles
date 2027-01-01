#!/usr/bin/env python3
"""Independent fit check for the Keyed Cube solids.

Everything is measured on the exported triangles: pegs and pockets are cut out
of the meshes as cross sections, and motion is swept with manifold3d booleans.
The outline library is only used to name shapes.

  python lab/keyed-cube/fit_check.py [--side 34] [--clearance C] [--quick]
"""
import argparse, json, math, subprocess, sys
from pathlib import Path
import numpy as np
import manifold3d as mf
import shapely
from shapely.geometry import Polygon
from shapely.ops import unary_union
from scipy.ndimage import distance_transform_edt, map_coordinates
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
JS = """
for (const f of %s) require(f);
const jobs=JSON.parse(require('fs').readFileSync(0,'utf8'));
console.log(JSON.stringify(jobs.map(([b,p])=>{const k=KeyedMesh.kit(b,p);
 return {p:k.params,floor:k.floor,down:k.printDown,parts:k.parts.map(q=>({v:q.v,f:q.f,c:q.center,s:q.size}))};})));
"""


def kits(jobs):
    files = [str(ROOT / "docs/geometry.js"), str(HERE / "shapes.js"), str(HERE / "keyed-mesh.js")]
    out = subprocess.run(["node", "-e", JS % json.dumps(files)], input=json.dumps(jobs),
                         capture_output=True, text=True, check=True).stdout
    return json.loads(out)


def solid(part, floor=0):
    v = np.array(part["v"]) - np.array(part["s"]) / 2 + np.array(part["c"]) - [0, 0, floor]
    m = mf.Manifold(mf.Mesh(v.astype(np.float32), np.array(part["f"], np.uint32)))
    assert m.status() == mf.Error.NoError and m.volume() > 0, m.status()
    return m


def uniform(i, cells, pegs=None):
    b = dict(cols=len(cells[0]), rows=len(cells), cells=cells, start=dict(x=0, y=0),
             cube={f: i for f in ("top", "bottom", "north", "south", "east", "west")})
    if pegs: b["pegs"] = pegs
    return b


def section(m, z):
    return m.slice(z).to_polygons()


# ---- 1. which peg top passes through which pocket mouth ----------------------
L, ST = 26.0, .05


def sdf(loops):
    ax = np.arange(-L, L + ST / 2, ST)
    X, Y = np.meshgrid(ax, ax, indexing="ij")
    inside = shapely.contains_xy(unary_union([Polygon(l) for l in loops]), X, Y)
    return (distance_transform_edt(~inside) - distance_transform_edt(inside)) * ST


def border(loops, step=.3):
    pts = []
    for l in loops:
        g = Polygon(l).exterior
        pts += [g.interpolate(d).coords[0] for d in np.arange(0, g.length, step)] + [tuple(p) for p in l]
    return np.array(pts)


def spin(p, deg):
    c, s = math.cos(math.radians(deg)), math.sin(math.radians(deg))
    return p @ np.array([[c, s], [-s, c]])


def overhang(field, pts, shifts):
    q = (pts[None] + shifts[:, None] + L) / ST
    return map_coordinates(field, [q[..., 0].ravel(), q[..., 1].ravel()], order=1,
                           mode="nearest").reshape(len(shifts), -1).max(1)


def best_overhang(field, pts, reach=8):
    """Least overhang of the peg rim past the pocket rim over every sideways
    shift up to reach and every yaw error to 4 degrees. Positive: blocked."""
    best = 1e9
    for yaw in (-4, -2, 0, 2, 4):
        q, centres, r, step = spin(pts, yaw), np.zeros((1, 2)), reach, .5
        while step > .01:
            g = np.arange(-r, r + 1e-9, step)
            grid = np.array(np.meshgrid(g, g)).reshape(2, -1).T
            c = (centres[:, None] + grid[None]).reshape(-1, 2)
            v = overhang(field, q, c)
            centres, r, step = c[np.argsort(v)[:4]], step * 1.5, step / 4
        best = min(best, v.min())
    return best


def matrix(ids, peg, hole, four):
    fields = {j: sdf(hole[j]) for j in ids}
    M = np.full((len(ids),) * 2, np.nan)
    for a, i in enumerate(ids):
        pts = border(peg[i])
        for b, j in enumerate(ids):
            quarters = range(1) if i in four or j in four else range(4)
            if i == j:
                if i in four: continue
                quarters = range(1, 4)  # the wrong way round must be refused
            M[a, b] = min(best_overhang(fields[j], spin(pts, 90 * q)) for q in quarters)
    return M, fields


# ---- 2. motion ---------------------------------------------------------------
DIRS = {"E": (1, 0), "N": (0, 1), "W": (-1, 0), "S": (0, -1)}


def tipped(cube, side, d, psi, off=(0, 0, 0), yaw=0):
    """Cube centred over the origin cell, still psi degrees short of landing
    after a tip in direction d. off and yaw are errors of the whole cube."""
    dx, dy = DIRS[d]
    hinge = np.array([-dx * side / 2, -dy * side / 2, 0])
    # the far side is up: rotate back about the border line behind the cube
    R = (0, -psi, 0) if d == "E" else (0, psi, 0) if d == "W" else (psi, 0, 0) if d == "N" else (-psi, 0, 0)
    c = cube.translate(-hinge).rotate(R).translate(hinge)
    if yaw:  # about a plumb line through the cube's own centre at this moment
        m = np.array(c.bounding_box()).reshape(2, 3).mean(0) * [1, 1, 0]
        c = c.translate(-m).rotate((0, 0, yaw)).translate(m)
    return c.translate(np.array(off, float))


def bite(a, b):
    return max(0.0, (a ^ b).volume())


def free_shift(cube, board, side, d, psi, axis, top=2.5, tol=.01):
    """Largest shift both ways along axis with no overlap."""
    out = top
    for sign in (1, -1):
        lo, hi = 0, top
        off = np.zeros(3); off[axis] = sign
        cube = cube.translate((0, 0, .002 if sign > 0 else 0))  # off the floor
        if bite(tipped(cube, side, d, psi), board) > 1e-5: return 0
        g = .1
        while g < top and bite(tipped(cube, side, d, psi, off * g), board) < 1e-5: lo, g = g, g + .1
        if g >= top: continue
        hi = g
        while hi - lo > tol:
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if bite(tipped(cube, side, d, psi, off * mid), board) < 1e-5 else (lo, mid)
        out = min(out, lo)
    return out


# ---- 3. resting height on the wrong peg --------------------------------------
def rest(field, pts, p):
    """Lowest pose of a flat face on the peg rim points that miss the pocket.
    Returns (gap at centre, gap at the highest edge)."""
    out = overhang(field, np.zeros((1, 2)), pts)
    half = p["side"] / 2 - p["rail"] - p["slack"]
    A = [[-1, -x, -y] for (x, y), o in zip(pts, out) if o > .02]
    b = [-(p["peg"] - p["mouth"])] * len(A)  # the worst case sinks into the mouth chamfer
    for x in (-half, half):
        for y in (-half, half):
            A.append([-1, -x, -y]); b.append(0)
    r = linprog([1, 0, 0], A, b, bounds=[(0, 9), (-1, 1), (-1, 1)])
    z, a, c = r.x
    return z, z + half * (abs(a) + abs(c))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--side", type=float, default=34)
    ap.add_argument("--clearance", type=float)
    ap.add_argument("--peg", type=float)
    ap.add_argument("--ids", default="SOQPFMXDT")
    ap.add_argument("--quick", action="store_true", help="skip the motion sweep")
    a = ap.parse_args()
    prm = {"side": a.side}
    if a.clearance: prm["clearance"] = a.clearance
    if a.peg: prm["peg"] = a.peg
    ids, four, bad = list(a.ids), set("SOQPFXD"), []
    made = kits([[uniform(i, ["...", "." + i + ".", "..."]), prm] for i in ids])
    p = made[0]["p"]; s = p["side"]; floor = made[0]["floor"]
    print("params", {k: round(v, 3) for k, v in p.items()})
    boards = {i: solid(k["parts"][0], floor) for i, k in zip(ids, made)}
    cubes = {i: solid(k["parts"][1]).translate((s, s, 0)).translate((0, 0, -floor)) for i, k in zip(ids, made)}
    peg = {i: section(boards[i].trim_by_plane((0, 0, 1), .001), p["peg"] - 1e-4) for i in ids}
    hole = {i: [l for l in section(cubes[i], p["mouth"] + .5) if np.abs(l).max() < s / 2 - 3.1 * s / 34] for i in ids}
    for i in ids:
        assert len(peg[i]) == len(hole[i]) == (4 if i == "F" else 1), (i, len(peg[i]), len(hole[i]))
    M, fields = matrix(ids, peg, hole, four)
    print("\nOverhang in mm of peg (row) past pocket (column), best shift, yaw and quarter turn:")
    print("     " + "".join(f"{j:>7}" for j in ids))
    for i, row in zip(ids, M): print(f"  {i}  " + "".join("     ok" if np.isnan(v) else f"{v:7.2f}" for v in row))
    for name, sub in (("default six SOQPFM", "SOQPFM"), ("all", a.ids)):
        k = [ids.index(c) for c in sub if c in ids]
        S = M[np.ix_(k, k)]; w = np.unravel_index(np.nanargmin(S), S.shape)
        print(f"  tightest refusal, {name}: peg {ids[k[w[0]]]} on hole {ids[k[w[1]]]}, {np.nanmin(S):.2f} mm")
    if np.nanmin(M) <= 0: bad.append("a wrong peg can enter")

    print("\nRest on a wrong peg, lowest over quarter turns and shifts to 1.5 mm:")
    g = np.arange(-1.5, 1.6, .75); low = []
    for i in ids:
        pts = border(peg[i], 1)
        for j in ids:
            if i == j and i in four: continue
            for q in (range(1, 4) if i == j else range(1) if i in four else range(4)):
                for x in g:
                    for y in g: low.append((*rest(fields[j], spin(pts, 90 * q) + [x, y], p), i, j))
    c = min(low); e = min(low, key=lambda t: t[1])
    print(f"  centre gap at least {c[0]:.2f} mm (peg {c[2]}, hole {c[3]}); raised edge at least {e[1]:.2f} mm (peg {e[2]}, hole {e[3]})")
    tilt = [t for t in low if t[1] > t[0] + .3]
    print(f"  {len(tilt)} of {len(low)} sampled rests are tilted, the others sit level and proud")
    if e[1] < p["peg"] - p["mouth"] - .01: bad.append("a wrong face can look seated")
    if a.quick: return finish(bad)

    inner = s - 2 * p["rail"] - .5  # a box inside the rails

    blank = boards[ids[0]] - mf.Manifold.cube((inner, inner, 20), True).translate((0, 0, 10.0005))
    print("\nTipping: overlap volume over the full quarter turn, each way, cube pushed to each corner of its rail play or turned 0.6 degrees")
    e = p["slack"] * .8  # the corners of the slack box, minus the facet sagitta
    turn = .6 * 34 / s
    steps = np.r_[np.arange(0, 36, .5), np.arange(36, 91, 2)]
    worst = 0
    for i in ids:
        w = 0
        for d in DIRS:
            for psi in steps:
                for x, y, yaw in ((e, e, 0), (e, -e, 0), (-e, e, 0), (-e, -e, 0), (0, 0, turn), (0, 0, -turn)):
                    w = max(w, bite(tipped(cubes[i], s, d, psi, (x, y, 0), yaw), boards[i]))
        print(f"  {i}: {w:.6f} mm3"); worst = max(worst, w)
    if worst > 1e-4: bad.append("a matching tip collides")

    print("\nSpare shift before a matching peg touches its pocket (rails removed), least over the landing:")
    for i in ids:
        pegonly = boards[i] ^ mf.Manifold.cube((inner, inner, 20), True).translate((0, 0, 10.01))
        r = [(free_shift(cubes[i], pegonly, s, d, psi, ax), psi, d) for d in ("E", "N", "W", "S")
             for ax in (0, 1) for psi in (0, .5, 1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 26)]
        m = min(r); print(f"  {i}: {m[0]:.2f} mm at {m[1]} degrees, {m[2]}; rails allow {p['slack']:.2f}")
        if m[0] < p["slack"]: bad.append(f"peg {i} does the centring")

    print("\nShift along the hinge, by degrees left to land: rails only / tightest peg")
    for psi in (0, 1, 2, 4, 6, 8, 12, 16, 20, 25, 30):
        r = free_shift(cubes["Q"], blank, s, "E", psi, 1)
        q = min(free_shift(cubes[i], boards[i] ^ mf.Manifold.cube((inner, inner, 20), True).translate((0, 0, 10.01)),
                           s, "E", psi, 1) for i in ids)
        print(f"  {psi:3}: {r:.2f} / {q:.2f}" + ("   (2.50 = free)" if max(r, q) > 2.4 else ""))

    print("\nHinge hold without friction: reaction direction inside the rail contact arc")
    hold = free = 999
    for t in range(0, 90):
        th = math.radians(t)
        for h in (.25, .5, .75, 1):  # slow level push on the trailing side face
            F = s / 2 * (math.cos(th) - math.sin(th)) / (s * math.sin(th) + s * h * math.cos(th))
            ang = math.degrees(math.atan2(1, -F)); hold = min(hold, ang - 90 + t, 180 - t - ang)
        al = th - math.pi / 4
        if al > 0:  # let go at the balance point: a square prism falling about its edge
            r, I = s / math.sqrt(2), 2 / 3 * s * s
            acc, w2 = r * math.sin(al) / I, 2 * r * (1 - math.cos(al)) / I
            H, N = r * (acc * math.cos(al) - w2 * math.sin(al)), 1 - r * (acc * math.sin(al) + w2 * math.cos(al))
            ang = math.degrees(math.atan2(N, H)); free = min(free, ang - 90 + t, 180 - t - ang)
    print(f"  least margin {hold:.0f} degrees for a slow push at a quarter of the height or above, {free:.0f} degrees when it falls free")
    if min(hold, free) < 5: bad.append("the edge can slide off its rail")

    drift(p, cubes["Q"], blank, s)
    route(prm, bad)
    finish(bad)


def drift(p, cube, blank, s):
    print("\nForty rolls:")
    cage = free_shift(cube, blank, s, "E", 0, 0)
    yaw = 0
    while bite(tipped(cube, s, "E", 0, (0, 0, .002), yaw + .05), blank) < 1e-5: yaw += .05
    r, c = p["rail"], p["rail"] + p["slack"]
    mu = .4
    capture = c - r * mu / math.hypot(1, mu)  # rail flank steeper than the friction angle
    rng = np.random.default_rng(1)
    slip = rng.uniform(-.6, .6, (20000, 40, 2))
    loose = np.abs(slip.cumsum(1)).max((1, 2))
    x = np.zeros((20000, 2)); top = 0
    for k in range(40):
        x = x + slip[:, k]; top = max(top, np.abs(x).max())
        x = np.clip(x, -cage, cage)
    print(f"  seated play {cage:.2f} mm and {yaw:.2f} degrees; rails pull in any error under {capture:.2f} mm (friction {mu})")
    print(f"  random slip to 0.6 mm a roll: largest error before landing {top:.2f} mm with rails, "
          f"median {np.median(loose):.1f} mm and worst {loose.max():.1f} mm without them")
    assert top < capture


def route(prm, bad):
    """A mixed cube over a 5x5 snake. Each cell gets the peg of the face that
    lands there, then the real parts are swept along the whole route."""
    cube = dict(top="S", bottom="M", north="O", south="Q", east="P", west="F")
    nxt = {"E": dict(bottom="east", east="top", top="west", west="bottom", north="north", south="south"),
           "N": dict(bottom="north", north="top", top="south", south="bottom", east="east", west="west")}
    nxt["W"] = {v: k for k, v in nxt["E"].items()}; nxt["S"] = {v: k for k, v in nxt["N"].items()}
    path = "EEEENWWWWNEEEENWWWWNEEEE"
    at, face, cells = (0, 0), dict(cube), [["."] * 5 for _ in range(5)]
    cells[4][0] = "M"; seq = []
    for d in path:
        at = (at[0] + DIRS[d][0], at[1] + DIRS[d][1])
        face = {k: face[v] for k, v in nxt[d].items()}
        b = face["bottom"]; seq.append((at, d, b))
        cells[4 - at[1]][at[0]] = "." if b == "M" else b
    b = dict(cols=5, rows=5, cells=["".join(r) for r in cells], cube=cube, start=dict(x=0, y=0))
    wrong = dict(b, cells=[r.translate(str.maketrans("OQPFS", "QPFSO")) for r in b["cells"]])
    k, kw = kits([[b, prm], [wrong, prm]])
    s, fl = k["p"]["side"], k["floor"]
    board, other = solid(k["parts"][0], fl), solid(kw["parts"][0], fl)
    c0 = solid(k["parts"][1], fl).translate((2 * s, 2 * s, 0))  # over the origin cell
    w, least, c = bite(c0.translate((-2 * s, -2 * s, 0)), board), 1e9, c0
    for at, d, f in seq:
        R = {"E": (0, 90, 0), "W": (0, -90, 0), "N": (-90, 0, 0), "S": (90, 0, 0)}[d]
        c = c.translate((0, 0, -s / 2)).rotate(R).translate((0, 0, s / 2))
        move = ((at[0] - 2) * s, (at[1] - 2) * s, 0)
        for psi in range(0, 91, 3): w = max(w, bite(tipped(c, s, d, psi).translate(move), board))
        if f != "M" and at != (0, 0): least = min(least, bite(c.translate(move), other))
    print(f"\nRoute on {b['cells']}: {len(seq)} tips, overlap {w:.6f} mm3; with pegs swapped every shaped cell overlaps by {least:.0f} mm3 or more")
    if w > 1e-4: bad.append("route collides")
    if least < 1: bad.append("a swapped peg was accepted")


def finish(bad):
    print("\n" + ("FAIL: " + "; ".join(bad) if bad else "PASS"))
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
