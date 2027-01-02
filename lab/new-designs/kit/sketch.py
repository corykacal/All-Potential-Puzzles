"""Rough 3D sketches of puzzles, and quick checks. Sizes in mm. Z is up.

    from sketch import *
    tray = box(80,60,10) - box(70,50,10).translate([0,0,3])     # boxes are centred in x,y and stand on z=0
    ball = Manifold.sphere(8,64).translate([0,0,11])
    start = [(tray,"navy"),(ball,"yellow")]
    win   = [(tray,"navy"),(ball.translate([60,0,0]),"yellow")]
    pair("idea.png", start, win)                 # both states side by side from one camera
    pair("draft.png", start, win, draft=True)    # smaller and faster, for your own checks
    film("how.png", [s0,s1,s2,s3])               # several states in a row
"""
import math, os, subprocess
from collections import deque
import random as _random
import numpy as np
from manifold3d import Manifold, CrossSection, Mesh
from shapely.geometry import Polygon, LineString, Point, box as rect2
from shapely.ops import unary_union
from shapely import affinity

COLORS = dict(red="#d8432f", yellow="#f2b62b", blue="#2f78c4", green="#5da845", teal="#2aa08a", purple="#7a5fb5",
    pink="#e07fa6", orange="#ee7f2d", navy="#3b4c5e", grey="#a7b0b9", white="#f3efe4", black="#23282e",
    brown="#8a5a3a", tan="#d8b98a", sky="#8cc4e8", lime="#a8cf45", silver="#c9ced4")

# ---------- shapes ----------
def box(x, y, z): return Manifold.cube([x, y, z]).translate([-x/2, -y/2, 0])
def rod(r, h, n=64, r2=None): return Manifold.cylinder(h, r, r if r2 is None else r2, n)     # stands on z=0
def ball(r, n=64): return Manifold.sphere(r, n)
def tube(r1, r0, h, n=96): return rod(r1, h, n) - rod(r0, h+2, n).translate([0, 0, -1])
def solid2(shape, h, z=0, twist=0, top=1.0):
    """Extrude any shapely shape (or list of them) from z to z+h."""
    shape = unary_union(shape) if isinstance(shape, (list, tuple)) else shape
    polys = [shape] if shape.geom_type == "Polygon" else [g for g in shape.geoms if g.geom_type == "Polygon"]
    loops = []
    for p in polys:
        p = p.normalize()
        loops.append(np.array(p.exterior.coords)[:-1][::1 if p.exterior.is_ccw else -1])
        for q in p.interiors: loops.append(np.array(q.coords)[:-1][::-1 if q.is_ccw else 1])
    c = CrossSection(loops)
    return Manifold.extrude(c, h, max(1, int(abs(twist)//5)), twist, (top, top)).translate([0, 0, z])
def rounded(x, y, r): return rect2(-x/2+r, -y/2+r, x/2-r, y/2-r).buffer(r, 24)      # shapely, rounded rectangle
def disc2(r): return Point(0, 0).buffer(r, 48)
def star2(r, r0=None, n=5):
    r0 = r0 or r*.45
    return Polygon([((r if k % 2 == 0 else r0)*math.sin(k*math.pi/n), (r if k % 2 == 0 else r0)*math.cos(k*math.pi/n)) for k in range(2*n)])
def heart2(w):
    t = np.linspace(0, 2*math.pi, 120, endpoint=False)
    return Polygon(np.c_[16*np.sin(t)**3, 13*np.cos(t)-5*np.cos(2*t)-2*np.cos(3*t)-np.cos(4*t)]*w/32)
def path2(points, width, round=True):
    return LineString(points).buffer(width/2, 16, cap_style=1 if round else 2, join_style=1 if round else 2)
def sweep_tube(points, r, n=16):
    """A round tube through 3D points: balls joined by hulls. Good for cords, rails, wires, tails."""
    b = [Manifold.sphere(r, n).translate(list(map(float, p))) for p in points]
    return Manifold.batch_boolean([Manifold.batch_hull([b[i], b[i+1]]) for i in range(len(b)-1)], OPADD)
def join(*a):
    a = a[0] if len(a) == 1 and isinstance(a[0], (list, tuple)) else a
    return Manifold.batch_boolean(list(a), OPADD)
def revolve2(points, n=96):
    """Turn a profile [(radius, height), ...] about the z axis."""
    return Manifold.revolve(CrossSection([np.array(Polygon(points).normalize().exterior.coords)[:-1][::-1]]), n)
from manifold3d import OpType
OPADD = OpType.Add

# ---------- checks ----------
def clash(a, b):
    """Overlap volume in cubic mm. Above about 1 is a real collision."""
    return max(0.0, (a ^ b).volume())
def sweep(moving, fixed, pose, steps=40, limit=1.0):
    """Move `moving` by pose(t), t from 0 to 1, against a list of fixed solids. Returns None if free, else the first t that hits."""
    for k in range(steps+1):
        m = pose(moving, k/steps)
        if any(clash(m, f) > limit for f in fixed): return k/steps
    return None
def explore(start, moves, goal=None, limit=2_000_000):
    """Full search. moves(state) gives (label, next) pairs. States must be hashable.
    Returns a dict: states, shortest, route, branching, deepest, and dead = states that cannot reach the goal."""
    dist, back, edges, order = {start: 0}, {start: None}, {}, [start]
    q, won = deque([start]), None
    while q:
        s = q.popleft(); out = edges[s] = list(moves(s))
        if won is None and goal and goal(s): won = s
        for lab, t in out:
            if t not in dist:
                dist[t] = dist[s]+1; back[t] = (s, lab); q.append(t); order.append(t)
                if len(dist) > limit: raise MemoryError("more than %d states" % limit)
    r = dict(states=len(dist), deepest=max(dist.values()), branching=round(sum(map(len, edges.values()))/len(dist), 2))
    if goal:
        goals = [s for s in dist if goal(s)]; r["goals"] = len(goals); r["shortest"] = None if won is None else dist[won]
        rev = {}
        for s, out in edges.items():
            for _, t in out: rev.setdefault(t, []).append(s)
        far = {g: 0 for g in goals}; q = deque(goals)
        while q:
            s = q.popleft()
            for t in rev.get(s, ()):
                if t not in far: far[t] = far[s]+1; q.append(t)
        r["dead"] = len(dist)-len(far)
        if far: r["hardest_start"] = max(far, key=far.get); r["hardest"] = far[r["hardest_start"]]
        if won is not None:
            s, route = won, []
            while back[s]: s, lab = back[s]; route.append(lab)
            r["route"] = route[::-1]
            n, t = 1, {start: 1}; layer = [start]           # number of shortest solutions
            for d in range(dist[won]):
                nxt = {}
                for s in layer:
                    for u in {u for _, u in edges[s]}:
                        if dist[u] == d+1: nxt[u] = nxt.get(u, 0)+t[s]
                t, layer = nxt, list(nxt)
            r["shortest_solutions"] = sum(v for s, v in t.items() if goal(s))
        r["_far"] = far
    r["_edges"] = edges
    return r
def careless(start, moves, goal, tries=200, cap=20000, seed=1):
    """Median number of random moves to win, never taking the last move straight back unless forced. None means over the cap."""
    rnd, res = _random.Random(seed), []
    for _ in range(tries):
        s, last, n = start, None, 0
        while not goal(s) and n < cap:
            opts = [t for _, t in moves(s)]; go = [t for t in opts if t != last] or opts
            if not go: n = cap; break
            last, s = s, rnd.choice(go); n += 1
        res.append(n)
    m = sorted(res)[len(res)//2]
    return None if m >= cap else m

# ---------- pictures ----------
_HERE = os.path.dirname(os.path.abspath(__file__))
def _drawer():
    """The drawing program. It is compiled from draw.c the first time (needs gcc)."""
    exe = os.path.join(_HERE, "draw")
    if not os.path.exists(exe): subprocess.run(["gcc", "-O3", "-march=native", "-ffast-math", "-o", exe, os.path.join(_HERE, "draw.c"), "-lm"], check=True)
    return exe
def _lin(c):
    f = lambda x: x/12.92 if x <= .04045 else ((x+.055)/1.055)**2.4
    return [f(v/255) for v in bytes.fromhex(COLORS.get(c, c).lstrip("#"))]
def _tris(scene, bend):
    """Triangles with corner normals. Edges that bend less than `bend` degrees look smooth."""
    rows, cosb = [], math.cos(math.radians(bend))
    for solid, color in scene:
        m = solid.to_mesh(); v = np.asarray(m.vert_properties)[:, :3].astype("f8"); f = np.asarray(m.tri_verts).astype("i8")
        if not len(f): raise ValueError("an empty %s part: check your cuts" % color)
        _, same = np.unique(np.round(v, 4), axis=0, return_inverse=True); same = same.reshape(-1)
        p = v[f]; fn = np.cross(p[:, 1]-p[:, 0], p[:, 2]-p[:, 0]); un = fn/(np.linalg.norm(fn, axis=1, keepdims=True)+1e-12)
        vid = same[f].reshape(-1); face = np.repeat(np.arange(len(f)), 3); order = np.argsort(vid, kind="stable"); vs, fs = vid[order], face[order]
        cuts = np.flatnonzero(np.diff(vs))+1; cn = np.zeros((len(vid), 3))
        size = np.diff(np.r_[0, cuts, len(vs)]); first = np.r_[0, cuts]
        for k in np.unique(size):                                # all corners that share k triangles at once
            g = first[size == k][:, None]+np.arange(k); F = fs[g]
            if k > 400: F = F[:, :400]; g = g[:, :400]
            for lo in range(0, len(F), max(1, 4_000_000//(k*k))):
                hi = lo+max(1, 4_000_000//(k*k)); A = un[F[lo:hi]]; B = fn[F[lo:hi]]
                near = (A @ A.transpose(0, 2, 1)) >= cosb; cn[order[g[lo:hi]]] = near.astype("f8") @ B
        cn /= np.linalg.norm(cn, axis=1, keepdims=True)+1e-12
        rows.append(np.c_[p.reshape(-1, 9), cn.reshape(-1, 9), np.tile(_lin(color), (len(f), 1))])
    return np.concatenate(rows).astype("f4")
def film(out, scenes, tilt=35, yaw=-28, draft=False, zoom=1.0, labels=None, size=None, bend=32, columns=None):
    """Draw states side by side with one camera and one scale. tilt: camera height in degrees (90 looks straight down).
    yaw: turns the camera round the object. zoom above 1 moves closer. Each picture is centred on what it shows."""
    from PIL import Image, ImageDraw
    w, h = size or ((460, 400) if draft else (900, 760))
    a, b = math.radians(yaw), math.radians(min(tilt, 89.9))
    right = np.array([math.cos(a), math.sin(a), 0]); fwd = np.array([-math.sin(a)*math.cos(b), math.cos(a)*math.cos(b), -math.sin(b)]); up = np.cross(right, fwd)
    data = [_tris(s, bend) for s in scenes]; spans = []
    for t in data:
        p = t[:, :9].reshape(-1, 3); u, v = p@right, p@up; spans.append((u.min(), u.max(), v.min(), v.max(), p[:, 2].min(), (p@fwd).mean()))
    W = max(max(s[1]-s[0], (s[3]-s[2])*w/h) for s in spans)*1.13/zoom
    columns = columns or len(scenes); rows = -(-len(scenes)//columns); g = 16
    sheet = Image.new("RGB", (w*columns+g*(columns-1), h*rows+g*(rows-1)), "white")
    for i, (t, s) in enumerate(zip(data, spans)):
        mid = right*(s[0]+s[1])/2+up*(s[2]+s[3])/2+fwd*s[5]
        head = np.array([w, h, len(t)], "i4").tobytes()+np.array([*right, *up, *fwd, *mid, W, s[4]], "f4").tobytes()
        r = subprocess.run([_drawer()], input=head+t.tobytes(), capture_output=True, env={**os.environ, **({"DRAW_FAST": "1"} if draft else {})})
        if r.returncode: raise RuntimeError("drawing failed: %s" % r.stderr[-300:])
        im = Image.frombytes("RGB", (w, h), r.stdout)
        if labels: ImageDraw.Draw(im).text((12, 10), labels[i], fill="#23282e")
        sheet.paste(im, ((i % columns)*(w+g), (i//columns)*(h+g)))
    sheet.save(out); return out
def pair(out, start, win, **k): return film(out, [start, win], **k)
