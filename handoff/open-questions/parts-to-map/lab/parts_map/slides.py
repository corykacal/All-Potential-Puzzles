"""Exact map of a puzzle whose parts slide, for parts of any polyhedral shape.

    python3 -B lab/parts_map/slides.py FILE.json              start to goal: a path, or the closed list of rooms
    python3 -B lab/parts_map/slides.py FILE.json --all        every component of the legal positions
    python3 -B lab/parts_map/slides.py FILE.json --gap -50 50 the smallest face offset at which the goal is reached
    python3 -B lab/parts_map/slides.py FILE.json --hands      how many bodies must move in different ways at the start
    add --check to confirm the answer again with the separate checker in this file, --json OUT to save the map

FILE is a parts file: convex pieces as corner lists in whole numbers ("pieces"), or boxes, in the plane ("dim": 2)
or in space. All loose parts may move at the same time, each in its own direction. Parts may touch.

This file turns shapes into planes and holds the checker. The search is slides.cpp, compiled on first use (needs g++).

How pieces become planes. Piece K of part i and piece L of part j, moved by u = t_j - t_i, overlap exactly when u
is inside the convex body K - L. So they are apart exactly when u is on the far side of one face plane of K - L.
The face normals of K - L are face normals of K, face normals of L turned round, and cross products of two edges.

Gaps. With a gap e every face plane n.x <= c of a piece moves to n.x <= c - e |n|. A negative e lets parts grow.
|n| is replaced by a fraction just below and just above. The two answers enclose the true one. A face of a piece
that lies inside its part, covered by other pieces, moves the other way, so that no slit opens between the pieces.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from math import gcd, isqrt, lcm

HERE = pathlib.Path(__file__).resolve().parent


# ---------- small exact geometry, in the plane and in space ----------

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])


def primitive(v):
    """The shortest whole-number vector in the direction of v."""
    m = lcm(*(F(x).denominator for x in v))
    w = [int(x * m) for x in v]
    g = gcd(*w)
    return tuple(x // g for x in w) if g else None


def hull(points):
    """Faces of a convex hull: {outward normal: (height, set of corner numbers)}. Exact."""
    dim = len(points[0])
    out = {}
    n = len(points)
    for ids in itertools.combinations(range(n), dim):
        p = points[ids[0]]
        if any(set(ids) <= f[1] for f in out.values()):
            continue
        if dim == 2:
            d = sub(points[ids[1]], p)
            v = (d[1], -d[0])
        else:
            v = cross(sub(points[ids[1]], p), sub(points[ids[2]], p))
        v = primitive(v)
        if v is None:
            continue
        h = dot(v, p)
        s = [dot(v, q) - h for q in points]
        if max(s) > 0 and min(s) < 0:
            continue
        if max(s) > 0:
            v, h, s = tuple(-x for x in v), -h, [-x for x in s]
        if min(s) == 0:
            raise ValueError("flat piece: every piece needs a positive volume")
        out[v] = (h, {k for k in range(n) if s[k] == 0})
    if len(out) <= dim:
        raise ValueError("flat piece: every piece needs a positive volume")
    return out


class Piece:
    """Convex piece with its corners and faces. `rate` tells how fast each face moves inward with the gap."""

    def __init__(self, points):
        pts = sorted({tuple(F(x) for x in p) for p in points})
        faces = hull(pts)
        used = sorted(set().union(*(f[1] for f in faces.values())))
        if len(pts[0]) == 3:      # points in the middle of an edge or a face are not corners
            used = [k for k in used if sum(k in f[1] for f in faces.values()) >= 3]
        else:
            used = [k for k in used if sum(k in f[1] for f in faces.values()) >= 2]
        new = {k: i for i, k in enumerate(used)}
        self.pts = [tuple(int(x) if x.denominator == 1 else x for x in pts[k]) for k in used]
        self.faces = {n: (h, frozenset(new[k] for k in ids if k in new)) for n, (h, ids) in faces.items()}
        self.edges = set()
        if len(self.pts[0]) == 3:
            for (a, x), (b, y) in itertools.combinations(self.faces.items(), 2):
                c = x[1] & y[1]
                if len(c) >= 2:
                    i, j = sorted(c)[:2]
                    d = primitive(sub(self.pts[j], self.pts[i]))
                    self.edges.add(max(d, tuple(-q for q in d)))
        self.rate = {n: F(0) for n in self.faces}

    def top(self, n):
        """Corner numbers of the face in direction n, and its height."""
        v = [dot(n, p) for p in self.pts]
        h = max(v)
        return h, [k for k, x in enumerate(v) if x == h]


def rank_vectors(vs):
    vs = [v for v in vs if any(v)]
    if not vs:
        return 0
    if len(vs[0]) == 2:
        return 1 if all(vs[0][0]*v[1] == vs[0][1]*v[0] for v in vs) else 2
    a = vs[0]
    c = next((cross(a, v) for v in vs if any(cross(a, v))), None)
    if c is None:
        return 1
    return 2 if all(dot(c, v) == 0 for v in vs) else 3


def difference_planes(K, L):
    """Planes n.u >= h outside the body K - L, as (n, corner of K, corner of L) with h = n.(k - l)."""
    dim = len(K.pts[0])
    normals = set(K.faces) | {tuple(-x for x in n) for n in L.faces}
    for a in K.edges:
        for b in L.edges:
            c = primitive(cross(a, b))
            if c:
                normals |= {c, tuple(-x for x in c)}
    out = []
    for n in normals:
        _, a = K.top(n)
        _, b = L.top(tuple(-x for x in n))
        flat = [sub(K.pts[k], K.pts[a[0]]) for k in a] + [sub(L.pts[k], L.pts[b[0]]) for k in b]
        if rank_vectors(flat) == dim - 1:
            out.append((n, a[0], b[0]))
    return out


# ---------- reading a parts file ----------

def box_corners(b):
    d = len(b) // 2
    return [tuple(b[k + d*s] for k, s in enumerate(c)) for c in itertools.product((0, 1), repeat=d)]


def maximal_boxes(boxes):
    """All boxes inside the union that cannot be made larger. Shrinking them shrinks the union without slits."""
    d = len(boxes[0]) // 2
    cuts = [sorted({b[k + d*s] for b in boxes for s in (0, 1)}) for k in range(d)]
    at = [{v: i for i, v in enumerate(c)} for c in cuts]
    cells = set()
    for b in boxes:
        cells |= set(itertools.product(*(range(at[k][b[k]], at[k][b[k + d]]) for k in range(d))))
    todo, seen, best = [(c, c) for c in cells], set(), set()
    while todo:
        lo, hi = todo.pop()
        if (lo, hi) in seen:
            continue
        seen.add((lo, hi))
        grown = False
        for k in range(d):
            for side in (0, 1):
                q = hi[k] + 1 if side else lo[k] - 1
                r = [range(lo[a], hi[a] + 1) for a in range(d)]
                r[k] = [q]
                if all(c in cells for c in itertools.product(*r)):
                    l2, h2 = list(lo), list(hi)
                    (h2 if side else l2)[k] = q
                    todo.append((tuple(l2), tuple(h2)))
                    grown = True
        if not grown:
            best.add((lo, hi))
    return sorted(tuple(cuts[k][lo[k]] for k in range(d)) + tuple(cuts[k][hi[k] + 1] for k in range(d)) for lo, hi in best)


class Puzzle:
    """Bodies of a parts file. Body 0 is everything that is held still, the others are loose."""

    def __init__(self, data, slitless=False):
        self.data = data
        self.warnings = []
        names, bodies = ["(still)"], [[]]
        goal = data.get("goal") or {}
        fixed = [p["name"] for p in data["parts"] if p.get("fixed")]
        if not fixed:
            out = [] if goal.get("out") == "any" else goal.get("out") or []
            fixed = [next((p["name"] for p in data["parts"] if p["name"] not in out), data["parts"][0]["name"])]
        for p in data["parts"]:
            boxes = [tuple(b) for b in p.get("boxes", [])]
            if slitless and boxes:
                boxes = maximal_boxes(boxes)
            pieces = [Piece(box_corners(b)) for b in boxes] + [Piece(q) for q in p.get("pieces", [])]
            if p["name"] in fixed:
                bodies[0] += pieces
            else:
                names.append(p["name"])
                bodies.append(pieces)
        self.names, self.bodies, self.fixed = names, bodies, fixed
        self.dim = len(next(k for b in bodies for k in b).pts[0])
        start = data.get("start") or {}

        def shift(n):
            s = start.get(n, [0]*self.dim)
            return tuple(F(x) for x in (s["shift"] if isinstance(s, dict) else s))
        base = shift(fixed[0]) if len(fixed) == 1 else (F(0),)*self.dim
        self.start = [sub(shift(n), base) for n in names[1:]]
        self.goal = goal

    def body(self, name):
        return 0 if name in self.fixed else self.names.index(name)


# ---------- faces that move with the gap ----------

def clip(poly, n, h):
    """Part of a convex polygon (corner list, maybe a segment) with n.x <= h."""
    out = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        a, b = dot(n, p) - h, dot(n, q) - h
        if a <= 0:
            out.append(p)
        if a*b < 0:
            t = F(a) / (a - b)
            out.append(tuple(x + t*(y - x) for x, y in zip(p, q)))
    return out


def has_size(poly):
    return len(poly) >= 2 and rank_vectors([sub(p, poly[0]) for p in poly]) == len(poly[0]) - 1


def face_polygon(K, n):
    ids = list(K.faces[n][1])
    if len(ids) <= 2:
        return [K.pts[i] for i in ids]
    c = tuple(sum(F(K.pts[i][k]) for i in ids) / len(ids) for k in range(3))
    edges = {}
    for m, (_, other) in K.faces.items():
        both = other & K.faces[n][1]
        if m != n and len(both) == 2:
            a, b = both
            edges.setdefault(a, []).append(b)
            edges.setdefault(b, []).append(a)
    order = [ids[0]]
    while len(order) < len(ids):
        order.append(next(x for x in edges[order[-1]] if x not in order[-2:] and x not in order))
    return [K.pts[i] for i in order]


def cover(poly, n, pieces):
    """How much of a face is covered from outside by other pieces: (covered somewhere, open somewhere)."""
    if not has_size(poly):
        return False, False
    for k, L in enumerate(pieces):
        if n in L.faces and dot(n, poly[0]) == L.faces[n][0]:
            continue
        inside, rest = poly, []
        for m, (h, _) in L.faces.items():
            if tuple(-x for x in m) == n:
                if dot(m, poly[0]) > h:
                    inside = []
                continue
            if m == n:
                if dot(m, poly[0]) > h:
                    inside = []
                continue
            rest.append(clip(inside, tuple(-x for x in m), -h))
            inside = clip(inside, m, h)
        if not has_size(inside):
            continue
        opened = any(cover(r, n, pieces[k + 1:])[1] for r in rest)
        return True, opened
    return False, True


def length_bounds(n, digits=10**6):
    """Fractions just below and just above |n|, equal if |n| is a whole number."""
    s = dot(n, n)
    r = isqrt(s)
    if r*r == s:
        return F(r), F(r)
    k = isqrt(s * digits * digits)
    return F(k, digits), F(k + 1, digits)


def set_rates(puzzle, upper):
    for b, pieces in zip(puzzle.names, puzzle.bodies):
        kinds = {}
        for i, K in enumerate(pieces):
            others = pieces[:i] + pieces[i + 1:]
            for n in K.faces:
                covered, opened = cover(face_polygon(K, n), n, others)
                kinds[i, n] = (covered, opened)
                K.rate[n] = length_bounds(n)[upper] * (-1 if covered and not opened else 1)
        for (i, n), (covered, opened) in kinds.items():
            back = tuple(-x for x in n)
            for j, L in enumerate(pieces):
                if covered and opened and j != i and back in L.faces and L.faces[back][0] == -pieces[i].faces[n][0]:
                    c2 = kinds[j, back]
                    if c2[0] and c2[1]:
                        w = f"part {b}: pieces {i} and {j} meet in a face that both show outside. A slit opens there for e > 0. Add a piece across it."
                        if w not in puzzle.warnings:
                            puzzle.warnings.append(w)


def solve_corner(planes):
    """Common point of `dim` planes n.x = c - e r as x = p + e w, or None."""
    ns = [p[0] for p in planes]
    d = len(ns[0])
    if d == 2:
        det = ns[0][0]*ns[1][1] - ns[0][1]*ns[1][0]
        if not det:
            return None
        def at(c):
            return (F(c[0]*ns[1][1] - c[1]*ns[0][1]) / det, F(ns[0][0]*c[1] - ns[1][0]*c[0]) / det)
    else:
        x, y, z = cross(ns[1], ns[2]), cross(ns[2], ns[0]), cross(ns[0], ns[1])
        det = dot(ns[0], x)
        if not det:
            return None
        def at(c):
            return tuple(F(c[0]*x[k] + c[1]*y[k] + c[2]*z[k]) / det for k in range(3))
    return at([p[1] for p in planes]), at([-p[2] for p in planes])


def gap_corners(K):
    """Every corner line (planes, p, w) of a piece and the gaps at which a further plane passes through it."""
    rows = [(n, K.faces[n][0], K.rate[n]) for n in K.faces]
    out, cuts = [], set()
    for t in itertools.combinations(rows, len(K.pts[0])):
        s = solve_corner(t)
        if not s:
            continue
        p, w = s
        for n, c, r in rows:
            a, b = c - dot(n, p), -r - dot(n, w)        # slack a + e b
            if b:
                e = -a / b
                x = tuple(q + e*v for q, v in zip(p, w))
                if all(dot(m, x) <= d - e*q for m, d, q in rows):
                    cuts.add(e)
        out.append((t, p, w))
    return rows, out, cuts


def piece_at(K, e):
    """The piece at gap e as a Piece whose corners remember how they move, or None if nothing is left."""
    rows, lines, _ = K.gap
    pts = {}
    for _, p, w in lines:
        x = tuple(q + e*v for q, v in zip(p, w))
        if all(dot(n, x) <= c - e*r for n, c, r in rows):
            pts.setdefault(x, (p, w))
    if len(pts) <= len(K.pts[0]):
        return None
    try:
        out = Piece(list(pts))
    except ValueError:
        return None
    out.move = [pts[tuple(F(v) for v in x)] for x in out.pts]
    return out


# ---------- the planes of all piece pairs ----------

class System:
    """Planes n.(t_j - t_i) + r e >= h and the piece pairs they belong to."""

    def __init__(self, puzzle, bodies=None):
        self.p, self.planes, self.pairs, index = puzzle, [], [], {}
        bodies = bodies or puzzle.bodies
        cache = {}
        moving = hasattr(next(k for b in bodies for k in b), "move")
        shapes = {}

        def key(K):         # equal pieces up to a shift have equal planes up to a shift
            return tuple(sub(q, K.pts[0]) for q in K.pts) if not moving else id(K)
        for b in bodies:
            for K in b:
                shapes[id(K)] = key(K)
        for i, j in itertools.combinations(range(len(bodies)), 2):
            for ki, K in enumerate(bodies[i]):
                for li, L in enumerate(bodies[j]):
                    k2 = (shapes[id(K)], shapes[id(L)])
                    if k2 not in cache:
                        cache[k2] = difference_planes(K, L)
                    ids = []
                    for n, x, y in cache[k2]:
                        if moving:
                            (p, v), (q, w) = K.move[x], L.move[y]
                            h, r = dot(n, p) - dot(n, q), -(dot(n, v) - dot(n, w))
                        else:
                            h, r = dot(n, K.pts[x]) - dot(n, L.pts[y]), 0
                        ids.append(self.number(index, (i, j, n, h, r)))
                    low, high = [[f(q[c] for q in P.pts) for c in range(puzzle.dim)] for P, f in ((K, min), (K, max))], \
                                [[f(q[c] for q in P.pts) for c in range(puzzle.dim)] for P, f in ((L, min), (L, max))]
                    bounds = [(float(low[0][c] - high[1][c]), float(low[1][c] - high[0][c])) for c in range(puzzle.dim)]
                    self.pairs.append((i, j, ids, bounds, (i, ki, j, li)))

    def number(self, index, q):
        if q not in index:
            index[q] = len(self.planes)
            self.planes.append(q)
        return index[q]

    def grouped(self, member):
        """The same planes when whole groups of bodies move as one, near the start: only pieces that touch there are kept."""
        out = object.__new__(System)
        out.p, out.planes, out.pairs, index = self.p, [], [], {}
        at = [(F(0),)*self.p.dim] + self.p.start
        for i, j, ids, _, tag in self.pairs:
            a, b = member[i], member[j]
            if a == b:
                continue
            u = sub(at[j], at[i])
            rows = [(self.planes[f][2], self.planes[f][3] - dot(self.planes[f][2], u)) for f in ids]
            if any(h < 0 for _, h in rows):
                continue
            s = 1 if a < b else -1
            new = [out.number(index, (min(a, b), max(a, b), tuple(s*c for c in n), h, F(0))) for n, h in rows]
            out.pairs.append((min(a, b), max(a, b), new, [(-1e30, 1e30)]*self.p.dim, tag))
        return out

    def plane(self, i, j, n, h):
        self.planes.append((i, j, n, F(h), F(0)))
        return len(self.planes) - 1

    def goal(self):
        """Text for the engine. Windows of a goal become planes against body 0."""
        g, p = self.p.goal, self.p
        if g.get("in"):
            rows = []
            for name, (lo, hi) in g["in"].items():
                b = p.body(name)
                for k in range(p.dim):
                    unit = tuple(int(c == k) for c in range(p.dim))
                    for s, v in ((1, lo[k]), (-1, hi[k])):
                        if v is not None:
                            rows.append(2*self.plane(0, b, tuple(s*c for c in unit), s*v))
            return 1, rows
        if g.get("out") == "any":
            return 4, []
        if g.get("out"):
            return 2, [p.body(n) for n in g["out"] if p.body(n)]
        return 0, []


def engine_path():
    src = HERE / "slides.cpp"
    tag = hashlib.sha256(src.read_bytes()).hexdigest()[:16]
    exe = pathlib.Path(tempfile.gettempdir()) / f"slides_{tag}"
    if not exe.exists():
        part = exe.with_suffix(f".{id(src)}")
        subprocess.run(["g++", "-O2", "-std=c++17", "-o", str(part), str(src)], check=True)
        part.replace(exe)
    return str(exe)


def run(system, goal=(0, []), gap=None, start=None, loose=None, options=()):
    """Call the engine. gap = (lowest, highest, gap of the start)."""
    p = system.p
    loose = len(p.bodies) - 1 if loose is None else loose
    start = start if start is not None else [x for t in p.start for x in t]
    size = max([1] + [abs(c) for b in p.bodies for K in b for q in K.pts for c in q])
    normals, out = {}, []
    out.append(f"{p.dim} {loose} {int(gap is not None)} {gap[0] if gap else 0} {gap[1] if gap else 0} {max(1, int(size)//4)}")
    out.append(str(len(system.planes)))
    for i, j, n, h, r in system.planes:
        m = lcm(F(h).denominator, F(r).denominator)
        k = normals.setdefault((i, j, n), len(normals))
        out.append(f"{i} {j} {' '.join(str(c*m) for c in n)} {int(r*m)} {int(h*m)} {k}")
    out.append(str(len(system.pairs)))
    for i, j, ids, box, _ in system.pairs:
        out.append(f"{i} {j} {len(ids)} {' '.join(map(str, ids))} {' '.join(f'{a!r} {b!r}' for a, b in box)}")
    out.append(" ".join(str(x) for x in start) + (f" {gap[2]}" if gap else ""))
    out.append(f"{goal[0]} {len(goal[1])} {' '.join(map(str, goal[1]))}" if goal[0] in (1, 2) else str(goal[0]))
    r = subprocess.run([engine_path(), *options], input="\n".join(out) + "\n", capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(f"engine failed ({r.returncode}): {r.stderr[:300]}")
    return json.loads(r.stdout)


# ---------- the questions ----------

def solve(puzzle, whole=False, options=(), goal=True):
    """Start to goal at gap 0. The answer holds the rooms, a path or a proof that there is none."""
    s = System(puzzle)
    g = s.goal() if goal and not whole else (0, [])
    r = run(s, g, options=(*options, *(("--all",) if whole else ("--tree",))))
    r["system"], r["goal_rows"] = s, g
    if r["answer"] == "possible":
        r["path"], r["direction"] = trace(r, puzzle)
    return r


def trace(r, puzzle):
    """Corners of the motion: start, one common point for every two rooms on the way, the goal."""
    d = puzzle.dim
    def split(v):
        v = [F(x) for x in v][:d*(len(puzzle.bodies) - 1)]
        return [tuple(v[k:k + d]) for k in range(0, len(v), d)]
    at, back = r["goal_room"], []
    while at > 0:
        back.append(split(r["rooms"][at]["joint"]))
        at = r["rooms"][at]["parent"]
    path = [list(puzzle.start)] + back[::-1]
    if "goal_point" in r:
        path.append(split(r["goal_point"]))
    path = [p for k, p in enumerate(path) if not k or p != path[k - 1]]
    return path, split(r["goal_direction"]) if "goal_direction" in r else None


def simplify(puzzle, system, path, direction=None):
    """Leave out corners of a path when the straight motion past them is legal, checked exactly."""
    k = 1
    while k < len(path) - 1:
        if check_path(puzzle.bodies, system, [path[k - 1], path[k + 1]]) is None:
            del path[k]
            k = max(1, k - 1)
        else:
            k += 1
    return path


def hands(puzzle, most=None, options=()):
    """Fewest groups of bodies that can start to move from the start, each group with its own direction.

    The body that is held still belongs to one group, so 2 means an ordinary move with two hands.
    For every smaller number each way to form groups is proved stuck by a closed list of rooms.
    """
    n = len(puzzle.bodies)
    tried, whole = 0, System(puzzle)

    def groups(k, pre=(0,), top=0):
        if len(pre) == n:
            if top == k - 1:
                yield pre
            return
        for v in range(min(top + 1, k - 1) + 1):
            yield from groups(k, pre + (v,), max(top, v))
    for k in range(2, (most or n) + 1):
        for m in groups(k):
            tried += 1
            r = run(whole.grouped(m), (3, []), start=[0]*(puzzle.dim*(k - 1)), loose=k - 1, options=options)
            if r["answer"] == "possible":
                v = [F(x) for x in r["goal_point"]]
                v = [x / max(map(abs, v)) for x in v]
                d = [(F(0),)*puzzle.dim] + [tuple(v[c:c + puzzle.dim]) for c in range(0, len(v), puzzle.dim)]
                return {"groups": k, "tried": tried, "member": dict(zip(puzzle.names, m)), "directions": d}
            if r["answer"] != "impossible":
                return {"groups": None, "tried": tried, "answer": r["answer"]}
    return {"groups": None, "tried": tried, "answer": "nothing moves"}


def first_legal_gap(s, puzzle, lo, hi):
    """Smallest gap in [lo, hi] at which no two pieces overlap at the start."""
    good = [(lo, hi)]
    at = [(F(0),)*puzzle.dim] + puzzle.start
    for i, j, ids, _, _ in s.pairs:
        u = sub(at[j], at[i])
        part = []
        for f in ids:
            _, _, n, h, r = s.planes[f]
            a = h - dot(n, u)                      # needs r e >= a
            if r == 0:
                x = (lo, hi) if a <= 0 else None
            elif r > 0:
                x = (max(lo, a/r), hi)
            else:
                x = (lo, min(hi, a/r))
            if x and x[0] <= x[1]:
                part.append(x)
        good = sorted({(max(a, c), min(b, d)) for a, b in good for c, d in part if max(a, c) <= min(b, d)})
        good = [x for k, x in enumerate(good) if not any(y[0] <= x[0] and x[1] <= y[1] for y in good[:k])]
        if not good:
            return None
    return good[0][0]


def critical_gap(data, lo, hi, options=()):
    """Smallest gap e in [lo, hi] at which the start is legal and reaches the goal, enclosed from both sides."""
    found, lo, hi = [], F(lo), F(hi)
    for upper in (0, 1):
        p = Puzzle(data, slitless=True)
        set_rates(p, upper)
        for b in p.bodies:
            for K in b:
                K.gap = gap_corners(K)
        cuts = sorted({c for b in p.bodies for K in b for c in K.gap[2] if lo < c < hi})
        edges = [lo] + cuts + [hi]
        best, work, where = None, {}, None
        for a, b in zip(edges, edges[1:]):
            bodies = [[q for q in (piece_at(K, (a + b) / 2) for K in part) if q] for part in p.bodies]
            if not all(bodies):
                p.warnings.append(f"a part vanishes at gap {float(a):g}")
                break
            s = System(p, bodies=bodies)
            e = first_legal_gap(s, p, a, b)
            if e is None:
                continue
            r = run(s, s.goal(), gap=(a, b, e), options=options)
            for k, v in r.get("work", {}).items():
                work[k] = work.get(k, 0) + v
            if r["answer"] == "stopped":
                return {"answer": "stopped", "work": work}
            if r["answer"] == "possible":
                best = F(r["gap"])
                path, direction = trace(r, p)
                where = {"rooms": len(r["rooms"]), "path": path, "direction": direction, "range": (a, b),
                         "path_error": check_path([[piece_at(K, best) for K in part if piece_at(K, best)] for part in p.bodies], s, path, direction)}
                break
        found.append((best, work, where))
        exact = all(length_bounds(n)[0] == length_bounds(n)[1] for b in p.bodies for K in b for n in K.faces)
        if exact:
            break
    vals = [f[0] for f in found]
    out = {"range": [lo, hi], "warnings": p.warnings, "work": found[0][1], "where": found[0][2]}
    if any(v is None for v in vals):
        return {"answer": "not within this range" if all(v is None for v in vals) else "at the end of the range", **out}
    return {"answer": "exact" if len(vals) == 1 else "enclosed", "gap": [min(vals), max(vals)], **out}


# ---------- the checker: uses corners of the pieces and nothing of the search ----------

def separated(K, L, u, v, normals, ray):
    """Are K and L + u + s v apart for all s in [0, 1] (or s >= 0)? Each normal covers an interval of s."""
    todo, spans = F(0), []
    for n in normals:
        a = min(dot(n, q) for q in L.pts) - max(dot(n, q) for q in K.pts) + dot(n, u)
        b = dot(n, v)
        if b == 0:
            if a >= 0:
                return True
        elif b > 0:
            spans.append((max(F(0), F(-a) / b), None))
        elif a >= 0:
            spans.append((F(0), F(-a) / b))
    for a, b in sorted(spans, key=lambda x: x[0]):
        if a > todo:
            return False
        if b is None or (not ray and b >= 1):
            return True
        todo = max(todo, b)
    return False


def check_path(bodies, system, path, direction=None):
    """None if every straight step is legal at all times, otherwise what goes wrong."""
    dim = len(path[0][0])
    zero = (F(0),)*dim
    normals = {}
    for i, j, ids, _, tag in system.pairs:
        normals[tag] = [system.planes[f][2] for f in ids]
    steps = [(a, [sub(y, x) for x, y in zip(a, b)], False) for a, b in zip(path, path[1:])]
    if len(path) == 1 and not direction:
        steps.append((path[0], [zero]*len(path[0]), False))
    if direction:
        steps.append((path[-1], direction, True))
    for k, (a, v, ray) in enumerate(steps):
        a, v = [zero] + list(a), [zero] + list(v)
        for i, j in itertools.combinations(range(len(bodies)), 2):
            for ki, K in enumerate(bodies[i]):
                for li, L in enumerate(bodies[j]):
                    if not separated(K, L, sub(a[j], a[i]), sub(v[j], v[i]), normals.get((i, ki, j, li), []), ray):
                        return f"step {k}: piece {ki} of body {i} meets piece {li} of body {j}"
    return None


def check_goal(puzzle, path, direction):
    g, end = puzzle.goal, [(F(0),)*puzzle.dim] + list(path[-1])
    if g.get("in"):
        return all((lo[k] is None or end[puzzle.body(n)][k] >= lo[k]) and (hi[k] is None or end[puzzle.body(n)][k] <= hi[k])
                   for n, (lo, hi) in g["in"].items() for k in range(puzzle.dim))
    v = [(F(0),)*puzzle.dim] + list(direction or [])
    if g["out"] == "any":
        return any(any(x) for x in v)
    return bool(direction) and all(v[puzzle.body(n)] != v[j] for n in g["out"] if puzzle.body(n)
                                   for j in range(len(v)) if j != puzzle.body(n))


def planes_enough(K, L, planes):
    """Does every shift at which K and L do not overlap satisfy one of the planes n.u >= h?
    The planes enclose a body. It must be bounded and all its corners must be differences of corners of K and L."""
    dim = len(K.pts[0])
    diff = {sub(a, b) for a in K.pts for b in L.pts}
    ns = [n for n, _ in planes]
    if dim == 2:
        rays = [(s*n[1], -s*n[0]) for n in ns for s in (1, -1)]
    else:
        rays = [tuple(s*c for c in cross(a, b)) for a, b in itertools.combinations(ns, 2) for s in (1, -1)]
    if rank_vectors(ns) < dim or any(any(r) and all(dot(n, r) <= 0 for n in ns) for r in rays):
        return False
    for t in itertools.combinations(planes, dim):
        s = solve_corner([(n, h, 0) for n, h in t])
        if s and all(dot(n, s[0]) <= h for n, h in planes) and s[0] not in diff:
            return False
    return True


def check_closed(puzzle, r):
    """None if the rooms and trees prove that the goal is out of reach, otherwise what is missing.

    For each room: take a legal motion that leaves it. Just after the last moment in the room some plane of the room fails,
    let it be the first one that fails. The tree splits all such positions further and every branch
    ends in another room or in a contradiction: a sum of planes with positive weights that says 0 > 0."""
    s, rooms = r["system"], [q["rows"] for q in r["rooms"]]
    planes, d, n = s.planes, puzzle.dim, len(puzzle.bodies) - 1
    at = [(F(0),)*d] + puzzle.start
    if any(dot(planes[f][2], sub(at[planes[f][1]], at[planes[f][0]])) < planes[f][3] for f in rooms[0]):
        return "the start is not in room 0"
    seen = {}
    for i, j, ids, _, (bi, ki, bj, li) in s.pairs:
        K, L = puzzle.bodies[bi][ki], puzzle.bodies[bj][li]
        base = sub(K.pts[0], L.pts[0])
        key = (tuple(sub(p, K.pts[0]) for p in K.pts), tuple(sub(p, L.pts[0]) for p in L.pts),
               tuple((planes[f][2], planes[f][3] - dot(planes[f][2], base)) for f in ids))
        if key not in seen:
            seen[key] = planes_enough(K, L, [planes[f][2:4] for f in ids])
        if not seen[key]:
            return f"planes of pieces {ki} and {li} are not enough"
    count = [0, 0]

    def total(mult):
        g, b = [0]*(d*n), 0
        for code, y in mult:
            y = int(y)
            if y < 0:
                return None
            i, j, nn, h, _ = planes[code >> 1]
            y = -y if code & 1 else y
            for c in range(d):
                g[(j - 1)*d + c] += y*nn[c]
                if i:
                    g[(i - 1)*d + c] -= y*nn[c]
            b += y*h
        return g, b

    def leaf(node, own, path, strict):
        count[1] += 1
        mult = [(c, y) for c, y in node[1:] if int(y)]
        if any(c not in path and c not in own for c, _ in mult):
            return False
        t = total(mult)
        if t is None or any(t[0]):
            return False
        return t[1] > 0 or (t[1] == 0 and all(c in path for c, _ in mult) and any(c in strict for c, _ in mult))

    def walk(node, own, path, strict):
        count[0] += 1
        if node[0] == "N":
            return leaf(node, own, path, strict)
        path, strict = set(path), set(strict)
        if node[0] == "S":
            rows = [2*f for f in s.pairs[node[1]][2]]
        elif node[0] == "R":
            rows = [2*f for f in rooms[node[1]]]
        else:
            return False
        if len(rows) != len(node) - 2:
            return False
        for c, kid in zip(rows, node[2:]):
            if node[0] == "S":
                if kid == 0 or not walk(kid, own, path | {c}, strict):
                    return False
                path.add(c ^ 1)
                strict.add(c ^ 1)
            elif kid == 0:
                if c not in path:
                    return False
            else:
                if not walk(kid, own, path | {c ^ 1}, strict | {c ^ 1}):
                    return False
                path.add(c)
        return True

    def bounded(w, own):
        """Planes of the room that keep body w[0] within fixed distances of body w[1], both ways on every axis."""
        want = []
        for c in range(d):
            for sg in (1, -1):
                v = [0]*(d*n)
                v[(w[0] - 1)*d + c] = -sg
                if w[1]:
                    v[(w[1] - 1)*d + c] = sg
                want.append(v)
        if len(w) != 2 + 2*d:
            return False
        for v, m in zip(want, w[2:]):
            m = [(c, y) for c, y in m if c >= 0]
            t = total(m)
            if any(c not in own for c, _ in m) or t is None or dot(t[0], v) <= 0 or not parallel(t[0], v):
                return False
        return True

    for q, rows in enumerate(rooms):
        own = [2*f for f in rows]
        if len(r["trees"][q]) != len(own):
            return f"room {q}: a side is missing"
        for k, t in enumerate(r["trees"][q]):
            if not walk(t, set(own), set(own[:k]) | {own[k] ^ 1}, {own[k] ^ 1}):
                return f"room {q}, side {k}: the tree does not hold"
    kind, goal = r["goal_rows"]
    for q, rows in enumerate(rooms):
        own = {2*f for f in rows}
        if kind == 1:
            m = [(c, y) for c, y in r["no_goal"][q]]
            t = total(m)
            if any(c not in own and c not in goal for c, _ in m) or t is None or any(t[0]) or t[1] <= 0:
                return f"room {q} may hold a goal"
        elif kind == 2:
            w = r["no_goal"][q]
            if not w or w[0] not in goal or w[1] == w[0] or not bounded(w, own):
                return f"room {q} may let a part go"
        elif kind == 4:
            w = r["no_goal"][q]
            if [x[:2] for x in w] != [[g, 0] for g in range(1, n + 1)] or not all(bounded(x, own) for x in w):
                return f"room {q} may let a part go"
    r["checked"] = {"nodes": count[0], "contradictions": count[1]}
    return None


def parallel(a, b):
    k = next(i for i, x in enumerate(b) if x)
    return all(a[i]*b[k] == b[i]*a[k] for i in range(len(a)))


def verify(puzzle, r):
    if r["answer"] == "possible":
        bad = check_path(puzzle.bodies, r["system"], r["path"], r["direction"])
        return bad or (None if check_goal(puzzle, r["path"], r["direction"]) else "the path does not end in the goal")
    if r["answer"] == "impossible":
        return check_closed(puzzle, r)
    return r["answer"]


# ---------- report ----------

def show(x):
    x = F(x)
    return str(x) if x.denominator < 1000 else f"{float(x):.6g}"


def steps(puzzle, path, direction):
    """What moves in every step, and how many bodies move in different ways (the still ones count as one)."""
    out = []
    moves = [[sub(y, x) for x, y in zip(a, b)] for a, b in zip(path, path[1:])] + ([direction] if direction else [])
    for k, v in enumerate(moves):
        out.append({"shift": {n: [str(c) for c in x] for n, x in zip(puzzle.names[1:], v) if any(x)},
                    "groups": len(set(v) | {(F(0),)*puzzle.dim}), "forever": bool(direction) and k == len(moves) - 1})
    return out


def as_map(puzzle, r):
    m = {"name": puzzle.data.get("name"), "answer": r["answer"], "solvable": {"possible": True, "impossible": False}.get(r["answer"]),
         "components": 1 + max(q["component"] for q in r["rooms"]),
         "rooms": [{"component": q["component"], "joined_to": q["parent"], "at": q["joint"],
                    "planes": [[*r["system"].planes[f][:2], list(map(int, r["system"].planes[f][2])), str(r["system"].planes[f][3])] for f in q["rows"]]}
                   for q in r["rooms"]],
         "links": r["links"], "work": r["work"]}
    if r["answer"] == "possible":
        m["path"] = [{n: [str(c) for c in x] for n, x in zip(puzzle.names[1:], p)} for p in r["path"]]
        m["steps"] = steps(puzzle, r["path"], r["direction"])
    if "trees" in r:
        m["certificate"] = {"trees": r["trees"], "no_goal": r.get("no_goal"),
                            "pairs": [[i, j, ids] for i, j, ids, _, _ in r["system"].pairs],
                            "planes": [[i, j, list(map(int, n)), str(h)] for i, j, n, h, _ in r["system"].planes]}
    return m


def main():
    a = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    a.add_argument("file")
    a.add_argument("--all", action="store_true")
    a.add_argument("--gap", nargs=2, metavar=("LOW", "HIGH"))
    a.add_argument("--hands", action="store_true")
    a.add_argument("--check", action="store_true")
    a.add_argument("--json")
    a.add_argument("--rooms", default="100000")
    a.add_argument("--time", default="600")
    o = a.parse_args()
    data = json.loads(pathlib.Path(o.file).read_text())
    limits = ("--rooms", o.rooms, "--time", o.time)
    if o.gap:
        g = critical_gap(data, F(o.gap[0]), F(o.gap[1]), limits)
        print(g["answer"], *(show(x) for x in g.get("gap", [])))
        for w in g.get("warnings", []):
            print("note:", w)
        if g.get("where"):
            print("path at this gap:", g["where"]["path_error"] or "checked")
        print("work:", g["work"])
        return
    p = Puzzle(data)
    if o.hands:
        h = hands(p, options=limits)
        print("groups with different directions needed for a first move:", h["groups"] or h["answer"], "| ways tried:", h["tried"])
        for n, k in h.get("member", {}).items():
            print(f"  {n}: group {k}, direction {' '.join(show(x) for x in h['directions'][k])}")
        return
    r = solve(p, o.all, limits)
    print(r["answer"] if not o.all else "all positions", "| rooms", len(r["rooms"]), "| components", 1 + max(q["component"] for q in r["rooms"]))
    if r["answer"] == "possible":
        r["path"] = simplify(p, r["system"], r["path"])
        for k, t in enumerate(steps(p, r["path"], r["direction"])):
            print(f"  {k + 1}. {t['groups']} groups{', forever' if t['forever'] else ''}:",
                  "; ".join(f"{n} {' '.join(show(c) for c in v)}" for n, v in t["shift"].items()))
    if o.check and not o.all:
        bad = verify(p, r)
        print("checker:", bad or "holds", r.get("checked", ""))
    print("work:", r["work"])
    if o.json:
        pathlib.Path(o.json).write_text(json.dumps(as_map(p, r)))


if __name__ == "__main__":
    main()
