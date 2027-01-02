"""Exact checks of the one-body construction in research/universal/one_body.md.

Nothing here uses floating point.  The tests compare the list of contact fields with a separate, direct
description of the space of positions, and then check the topology of that space by collapsing it.
"""
import os
import random
import sys
import unittest
from fractions import Fraction as F
from itertools import combinations
from math import lcm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from one_body import (blocked, det3, dot, ear_of, fields, graph_segments, height, in_core, in_disc, inside_centre,
                      inside_ear, on_graph, outside, plan, pose, seen, solve3, subsets, window)

SPHERE, WEDGE, TWICE, HAT = (0, [()]), (1, [()]), (1, [(1, 1)]), (1, [(1, 1, -1)])
S3 = (2, [(1, 1), (2, 2, 2), (1, 2, 1, 2)])
TORUS = (2, [(1, 2, -1, -2)])
PLANE = ("rooms", 3, [(0, 1), (1, 2), (0, 2)])      # three rooms, one page for every pair: projective plane


def make(case):
    return plan(*case[1:]) if case[0] == "rooms" else plan(*subsets(*case))


def same_cover(U, hole, extra=()):
    """Do the open convex sets U cover exactly the points where hole() is true?

    Membership is constant on each cell of the arrangement of all lines involved.  One point of every vertex,
    edge and face is tested, so a positive answer is a proof and not a sample."""
    L = set()
    for a, c in [h for S in U for h in S] + list(extra):
        k = a[0] if a[0] else a[1]
        L.add((a[0] / k, a[1] / k, c / k))
    L = sorted(L)
    xs = {c for a, b, c in L if b == 0}
    for (a, b, c), (p, q, r) in combinations(L, 2):
        D = a * q - b * p
        if D:
            xs.add((c * q - b * r) / D)
    def spread(v):
        v = sorted(v)
        return [v[0] - 1] + [t for p, q in zip(v, v[1:]) for t in (p, (p + q) / 2)] + [v[-1], v[-1] + 1]
    for x in spread(xs):
        for y in spread({(c - a * x) / b for a, b, c in L if b}):
            if any(all(a[0] * x + a[1] * y > c for a, c in S) for S in U) != hole((x, y)):
                return False
    return True


def lines_of_graph(P):
    return [((q[1] - p[1], p[0] - q[0]), (q[1] - p[1]) * p[0] + (p[0] - q[0]) * p[1]) for p, q in graph_segments(P)]


def cells(P):
    """closed convex pieces of the space of positions before the windows are opened"""
    out, zero = [], (F(0), F(0))
    for p, q in graph_segments(P):
        out.append((("floor",), [pose(P, p, zero, F(0)), pose(P, q, zero, F(0))]))
    for j in range(P.m + 1):
        b, one = P.b[j], F(1)
        for p, q in graph_segments(P):
            if in_disc(P, j, ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)):
                out.append((("wall", j, p, q), [pose(P, p, zero, F(0)), pose(P, q, zero, F(0)),
                                                pose(P, q, b, one), pose(P, p, b, one)]))
        for i, ((x0, y0), (x1, y1)) in enumerate(zip(P.knots, P.knots[1:])):
            out.append((("cap", j), [pose(P, X, b, one) for X in ((x0, -P.H), (x1, -P.H), (x1, y1), (x0, y0))]))
            if ear_of(P, i) in P.sets[j]:
                out.append((("cap", j), [pose(P, X, b, one) for X in ((x0, y0), (x1, y1), (x1, P.top), (x0, P.top))]))
    return out


def integral(f):
    """each inequality as an integer row (A, c): A.xi > c in the six pose coordinates xi = (q, w)"""
    out = []
    for a, c in f.ineqs:
        s = f.station                               # a.(w x s) = w.(s x a)
        A = list(a) + [s[1] * a[2] - s[2] * a[1], s[2] * a[0] - s[0] * a[2], s[0] * a[1] - s[1] * a[0], c]
        k = lcm(*(x.denominator for x in A))
        out.append([int(x * k) for x in A])
    return out


def overlap(rows, cell):
    """vertices of cell cut down to the closure of the blocked set, or None if the open set misses the cell

    Cell vertices are integers after doubling, which also doubles the constants of the rows."""
    val = [[sum(x * y for x, y in zip(r, v)) - 2 * r[6] for v in cell] for r in rows]
    if any(max(r) <= 0 for r in val):
        return None
    poly = [(tuple(F(x, 2) for x in v), [F(r[i]) for r in val]) for i, v in enumerate(cell)]
    for k in range(len(rows)):
        new = []
        for (p, u), (q, v) in zip(poly, poly[1:] + poly[:1]):
            if u[k] >= 0:
                new.append((p, u))
            if u[k] * v[k] < 0:
                t = u[k] / (u[k] - v[k])
                new.append((tuple(x + t * (y - x) for x, y in zip(p, q)), [x + t * (y - x) for x, y in zip(u, v)]))
        poly = new
    if not poly or not all(sum(u[k] for _, u in poly) > 0 for k in range(len(rows))):
        return None
    return [p for p, _ in poly]


def cayley(a):
    """(I + A)(I - A)^-1 for the cross product matrix A of a: a rational rotation matrix"""
    n, (x, y, z) = dot(a, a), a
    A = [[0, -z, y], [z, 0, -x], [-y, x, 0]]
    I = [[int(i == j) for j in range(3)] for i in range(3)]
    return [[((1 - n) * I[i][j] + 2 * A[i][j] + 2 * a[i] * a[j]) / (1 + n) for j in range(3)] for i in range(3)]


def rod(f, size):
    """vertices of Q/2 + [0, 10 B] e for Q = closure of the blocked set cut by a cube, and an interior point"""
    planes = list(f.ineqs) + [(tuple(F(s * (i == k)) for i in range(3)), -size) for k in range(3) for s in (1, -1)]
    V = set()
    for tri in combinations(planes, 3):
        M = [t[0] for t in tri]
        if det3(M):
            v = solve3(M, [t[1] for t in tri])
            if all(dot(a, v) >= c for a, c in planes):
                V.add(v)
    big = max(abs(x) for x in f.escape)
    pts = [tuple(x / 2 + k * y / big for x, y in zip(v, f.escape)) for v in V for k in (0, 10 * size)]
    centre = tuple(sum(p[i] for p in pts) / len(pts) for i in range(3))
    assert all(dot(a, centre) > c / 2 for a, c in f.ineqs)
    return f, pts, centre


# ------------------------------------------------------------------ topology of the space of positions
def complex_of(P):
    """triangulation of the space of positions after the windows are opened, and of the target inside it"""
    full, kept = set(), set()

    def add(simplex, keep=False):
        s = frozenset(simplex)
        for k in range(1, len(s) + 1):
            for t in combinations(s, k):
                full.add(frozenset(t))
                if keep:
                    kept.add(frozenset(t))

    def quad(a, b, c, d, keep):
        add((a, b, c), keep)
        add((a, c, d), keep)
    pts = sorted({v for s in graph_segments(P) for v in s})
    segs = []                                       # split the long bottom side at all knots
    for p, q in graph_segments(P):
        if p[1] == q[1] == -P.H:
            xs = [k[0] for k in P.knots]
            segs += [((a, -P.H), (b, -P.H)) for a, b in zip(xs, xs[1:])]
        elif p[1] == q[1] == P.top:
            xs = [k[0] for k in P.knots if p[0] <= k[0] <= q[0]]
            segs += [((a, P.top), (b, P.top)) for a, b in zip(xs, xs[1:])]
        elif p[0] == q[0] and p[1] != q[1]:
            ys = sorted({p[1], q[1]} | {v[1] for v in pts if v[0] == p[0] and min(p[1], q[1]) < v[1] < max(p[1], q[1])})
            segs += [((p[0], a), (p[0], b)) for a, b in zip(ys, ys[1:])]
        else:
            segs.append((p, q))
    for p, q in segs:
        add((("f", p), ("f", q)), True)
    for j in range(P.m + 1):
        top = ("c", j)
        opened = {window(P, j, p)[1]: p for p in P.sets[j]} if j else {}
        for p, q in segs:
            mid = ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
            if not in_disc(P, j, mid):
                continue
            eps = F(1, 1000)                        # a boundary side of the disc has exterior points nearby
            n = (q[1] - p[1], p[0] - q[0])
            rim = not all(in_disc(P, j, (mid[0] + s * eps * n[0], mid[1] + s * eps * n[1])) for s in (1, -1))
            a, b = ("f", p), ("f", q)
            c, d = (j, q), (j, p)
            if mid in opened:
                assert not rim
                inner = [("w", j, mid, i) for i in range(4)]
                outer = [a, b, c, d]
                for i in range(4):
                    k = (i + 1) % 4
                    add((outer[i], outer[k], inner[i]))
                    add((outer[k], inner[i], inner[k]))
            else:
                quad(a, b, c, d, rim)
        # cap: cone each trapezoid from a private centre, glued along the graph and along vertical cuts
        for i, ((x0, y0), (x1, y1)) in enumerate(zip(P.knots, P.knots[1:])):
            boxes = [[(x0, -P.H), (x1, -P.H), (x1, y1), (x0, y0)]]
            if ear_of(P, i) in P.sets[j]:
                boxes.append([(x0, y0), (x1, y1), (x1, P.top), (x0, P.top)])
            for k, box in enumerate(boxes):
                ring = []
                for u, v in zip(box, box[1:] + box[:1]):
                    ring.append(u)
                    if u[0] == v[0]:                # extra graph vertices on a vertical cut
                        mids = sorted([w for w in pts if w[0] == u[0] and min(u[1], v[1]) < w[1] < max(u[1], v[1])],
                                      reverse=u[1] > v[1])
                        ring += mids
                for u, v in zip(ring, ring[1:] + ring[:1]):
                    if u != v:
                        add(((j, u), (j, v), (top, i, k)), True)
    return full, kept


def collapse(full, kept):
    """remove free pairs outside kept; return what is left"""
    full = set(full)
    up = {}
    for s in full:
        for v in s:
            if len(s) > 1:
                up.setdefault(s - {v}, set()).add(s)
    stack = [s for s in full if s not in kept]
    while stack:
        s = stack.pop()
        if s not in full or s in kept:
            continue
        over = up.get(s, ())
        if len(over) == 1:
            t = next(iter(over))
            if t in kept or up.get(t):
                continue
            full -= {s, t}
            for u in (s, t):
                for v in u:
                    r = u - {v}
                    if r in up:
                        up[r].discard(u)
                        stack.append(r)
    return full


def relators(P, kept):
    """edge-path presentation of the target: free generators of the floor graph and one word per page"""
    edges = [tuple(sorted(s, key=repr)) for s in kept if len(s) == 2 and all(v[0] == "f" for v in s)]
    near = {}
    for a, b in edges:
        near.setdefault(a, []).append(b)
        near.setdefault(b, []).append(a)
    root = min(near, key=repr)
    seen_, stack, tree = {root}, [root], set()
    while stack:
        a = stack.pop()
        for b in sorted(near[a], key=repr):
            if b not in seen_:
                seen_.add(b)
                tree.add(frozenset((a, b)))
                stack.append(b)
    assert len(seen_) == len(near)
    gen = {}
    for a, b in edges:
        if frozenset((a, b)) not in tree:
            gen[(a, b)] = len(gen) + 1
    words = []
    for j in range(P.m + 1):                        # walk once around the disc of page j along its walls
        adj = {}
        for s in kept:
            if len(s) == 3 and sum(v[0] == "f" for v in s) == 2 and any(v[0] == j for v in s):
                a, b = [v for v in s if v[0] == "f"]
                adj.setdefault(a, []).append(b)
                adj.setdefault(b, []).append(a)
        assert all(len(v) == 2 for v in adj.values())
        start = min(adj, key=repr)
        prev, cur, w = None, start, []
        while True:
            nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
            w += [gen[(cur, nxt)]] if (cur, nxt) in gen else [-gen[(nxt, cur)]] if (nxt, cur) in gen else []
            prev, cur = cur, nxt
            if cur == start:
                break
        assert sum(1 for _ in adj) >= 3
        words.append(w)
    return len(gen), words


def eliminate(n, words):
    """drop a generator together with a relator in which it occurs exactly once, as long as possible"""
    def reduce(w):
        out = []
        for g in w:
            if out and out[-1] == -g:
                out.pop()
            else:
                out.append(g)
        while len(out) > 1 and out[0] == -out[-1]:
            out = out[1:-1]
        return out
    words, live = [reduce(w) for w in words], set(range(1, n + 1))
    while True:
        best = min(((len(w), k, i) for k, w in enumerate(words) for i, g in enumerate(w)
                    if sum(abs(h) == abs(g) for h in w) == 1), default=None)
        if best is None:
            break
        _, k, i = best
        w = words.pop(k)
        g, rest = w[i], w[i + 1:] + w[:i]           # g rest = 1
        image = {g: [-h for h in reversed(rest)], -g: rest}
        words = [reduce([h for x in v for h in image.get(x, [x])]) for v in words]
        live.discard(abs(g))
    name = {g: i + 1 for i, g in enumerate(sorted(live))}
    return len(live), [[name[abs(g)] * (1 if g > 0 else -1) for g in w] for w in words]


def group_order(n, words, limit=4000):
    """Todd-Coxeter enumeration of the cosets of the trivial subgroup"""
    G = [g for i in range(1, n + 1) for g in (i, -i)]
    table, parent = [dict()], [0]

    def find(c):
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c

    def merge(a, b):
        todo = [(a, b)]
        while todo:
            a, b = map(find, todo.pop())
            if a == b:
                continue
            a, b = min(a, b), max(a, b)
            parent[b] = a
            for g, c in list(table[b].items()):
                c = find(c)
                if g in table[a]:
                    todo.append((table[a][g], c))
                else:
                    table[a][g] = c
                if -g in table[c] and find(table[c][-g]) != a:
                    todo.append((table[c][-g], a))
                table[c][-g] = a

    def step(c, g):
        c = find(c)
        if g not in table[c]:
            table.append({-g: c})
            parent.append(len(parent))
            table[c][g] = len(table) - 1
            if len(table) > limit:
                raise OverflowError
        return find(table[c][g])
    c = 0
    while c < len(table):
        if find(c) == c:
            for w in words:
                e = c
                for g in w:
                    e = step(e, g)
                merge(e, c)
                if find(c) != c:
                    break
            if find(c) == c:
                for g in G:
                    step(c, g)
        c += 1
    return sum(find(c) == c for c in range(len(table)))


class OneBody(unittest.TestCase):
    def test_escape_directions(self):
        """every blocked set survives a push along its escape direction"""
        for case in (SPHERE, WEDGE, PLANE, HAT, TORUS):
            P = make(case)
            for f in fields(P):
                self.assertTrue(any(f.escape))
                self.assertTrue(all(dot(a, f.escape) >= 0 for a, _ in f.ineqs))

    def test_planar_covers_are_exact(self):
        for case in (SPHERE, WEDGE, PLANE):
            P = make(case)
            extra = lines_of_graph(P)
            everything = P._replace(sets=[tuple(range(P.n))])
            self.assertTrue(same_cover(outside(P, set(range(P.n))), lambda X: not in_disc(everything, 0, X), extra))
            for j in range(P.m + 1):
                self.assertTrue(same_cover(outside(P, set(P.sets[j])), lambda X: not in_disc(P, j, X), extra))
        for P in (make(SPHERE), make(WEDGE)):
            U = outside(P, set(range(P.n))) + inside_centre(P) + [u for p in range(P.n) for u in inside_ear(P, p)]
            self.assertTrue(same_cover(U, lambda X: not on_graph(P, X), lines_of_graph(P)))
        # the page directions, at height one
        for case in (SPHERE, PLANE, HAT):
            P = make(case)
            U = [[((a[0], a[1]), -a[2]) for a, c in f.ineqs[:-1]] for f in fields(P)
                 if f.kind == "page" and len(f.ineqs) > 1]
            self.assertTrue(same_cover(U, lambda y: y not in P.b))

    def test_fields_miss_the_space_except_the_windows(self):
        for case in (SPHERE, WEDGE, PLANE):
            P = make(case)
            C, hits = [(label, [tuple(int(2 * x) for x in v) for v in cell]) for label, cell in cells(P)], 0
            self.assertTrue(all(tuple(F(x, 2) for x in w) == v
                                for (_, a), (_, b) in zip(C, cells(P)) for w, v in zip(a, b)))
            for f in fields(P):
                rows = integral(f)
                for label, cell in C:
                    r = overlap(rows, cell)
                    if r is None:
                        continue
                    self.assertEqual(f.kind[0], "window")
                    self.assertEqual(label[:2], ("wall", f.kind[1]))
                    p, q = label[2], label[3]
                    self.assertTrue(all(0 < v[2] < 1 and min(p[0], q[0]) < v[0] < max(p[0], q[0]) for v in r))
                    self.assertTrue(P.ears[f.kind[2]][0] < r[0][0] < P.ears[f.kind[2]][1])
                    hits += 1
            self.assertEqual(hits, sum(map(len, P.sets)))

    def test_membership_on_mixed_samples(self):
        """fields and the direct description agree at positions on, near and off every stratum"""
        rng = random.Random(7)
        for case, count in ((SPHERE, 400), (WEDGE, 700), (PLANE, 600)):
            P = make(case)
            fs, inside = fields(P), 0
            X1 = P.knots[-1][0]
            for _ in range(count):
                j = rng.randrange(P.m + 1)
                d = rng.choice([F(0), F(1), F(rng.randint(1, 99), 100), F(rng.randint(-5, 105), 100), F(1, 2)])
                Y = (d * P.b[j][0], d * P.b[j][1])
                if rng.random() < .15:
                    Y = (Y[0] + F(rng.randint(-2, 2), 50), Y[1] + F(rng.randint(-2, 2), 50))
                how = rng.random()
                if how < .5:
                    p, q = rng.choice(graph_segments(P))
                    t = F(rng.randint(0, 40), 40)
                    X = (p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1]))
                elif how < .6 and P.sets[j] and j:
                    c = window(P, j, rng.choice(P.sets[j]))[1]
                    t = F(rng.randint(-6, 6), 20000)
                    X = (c[0] + t, height(P, c[0] + t))
                    d = F(1, 2) + F(rng.randint(-3, 3), 3000)
                    Y = (d * P.b[j][0], d * P.b[j][1])
                else:
                    X = (F(rng.randint(-10, int(10 * X1) + 10), 10), F(rng.randint(-10 * int(P.H) - 10, 20), 10))
                wz = None if rng.random() < .9 else -P.L * X[1] + F(rng.randint(-1, 1), 30)
                xi = pose(P, X, Y, d, wz)
                legal = in_core(P, X, Y, d) and xi[5] == -P.L * X[1]
                self.assertEqual(not any(blocked(f, xi) for f in fs), legal, (j, X, Y, d, wz))
                inside += legal
            self.assertGreater(inside, count // 5)

    def test_collapse_and_topology(self):
        for case, order in ((SPHERE, 1), (WEDGE, None), (PLANE, 2), (TWICE, 2), (HAT, 1), (S3, 6), (TORUS, None)):
            P = make(case)
            full, kept = complex_of(P)
            self.assertEqual(collapse(full, kept), kept)
            chi = sum((-1) ** (len(s) + 1) for s in kept)
            self.assertEqual(chi, 1 - P.n + P.m)
            n, words = relators(P, kept)
            self.assertEqual(n, P.n + 1)
            k, short = eliminate(n, words)
            self.assertEqual(len(short) - k, P.m - P.n)
            if order:
                self.assertEqual(group_order(k, short), order)
            else:                                   # free on one generator, or one commutator
                self.assertIn((k, sorted(map(len, short))), ((1, [0]), (2, [4])))

    def test_a_missing_window_is_noticed(self):
        """without the windows the space is a different one, so the windows are needed"""
        P = make(PLANE)
        full, kept = complex_of(P)
        solid = set(full)
        for j in range(1, P.m + 1):
            for p in P.sets[j]:
                c = window(P, j, p)[1]
                ring = [("w", j, c, i) for i in range(4)]
                for s in ((0, 1, 2), (0, 2, 3)):
                    for k in range(1, 4):
                        solid |= {frozenset(ring[i] for i in t) for t in combinations(s, k)}
        self.assertNotEqual(collapse(solid, kept), kept)
        self.assertEqual(sum((-1) ** (len(s) + 1) for s in solid) - sum((-1) ** (len(s) + 1) for s in full),
                         sum(map(len, P.sets)))

    def test_actual_rotations_at_a_long_lever(self):
        """rods cut from the fields, moved by true rotation matrices, exact rational arithmetic

        A legal position keeps every trimmed pair of rods apart, shown by a separating plane.  An illegal
        position makes some pair share a point, shown by the point."""
        rng, R, trim = random.Random(3), 10 ** 12, F(1, 10 ** 4)
        for case, count in ((SPHERE, 24), (WEDGE, 8)):
            P = make(case)
            size = 4 * (max(P.H, P.knots[-1][0]) + 2)
            rods = [rod(f, size) for f in fields(P)]
            C = [cell for _, cell in cells(P)]
            for trial in range(2 * count):
                cell = rng.choice(C)
                t = [F(rng.randint(1, 9)) for _ in cell]
                xi = tuple(sum(a * v[i] for a, v in zip(t, cell)) / sum(t) for i in range(6))
                if trial % 2:                       # push the position off the space
                    xi = tuple(x + F(rng.choice((-1, 1)) * rng.randint(20, 40), 100) for x in xi)
                elif any(blocked(f, xi) for f, *_ in rods):
                    continue                        # inside a window
                U = cayley([w / (2 * R) for w in xi[3:]])
                met = False
                for f, points, centre in rods:
                    o = [R * x for x in f.station]
                    d = [xi[i] + dot(U[i], o) - o[i] for i in range(3)]
                    if blocked(f, xi):
                        c = [x / 2 for x in d]      # d = U c + c2 with c, c2 in the rod
                        c2 = [d[i] - dot(U[i], c) for i in range(3)]
                        if all(dot(a, x) > b / 2 + trim * (dot(a, centre) - b / 2)
                               for a, b in f.ineqs for x in (c, c2)) and max(map(abs, d)) < size / 2:
                            met = True
                        continue
                    def apart(a):
                        back = [sum(U[i][k] * a[i] for i in range(3)) for k in range(3)]
                        low = [trim * dot(n, centre) + (1 - trim) * min(dot(n, v) for v in points) for n in (a, back)]
                        return dot(a, d) < sum(low)
                    if trial % 2 == 0:
                        self.assertTrue(any(apart(a) for a, _ in f.ineqs))
                if trial % 2:
                    self.assertTrue(met)

    def test_one_vertical_serves_all_fields(self):
        for case in (SPHERE, WEDGE, PLANE, HAT):
            fs, up = fields(make(case)), (F(3, 1000), F(7, 10 ** 5), F(1))
            flat = {}
            for f in fs:
                e = f.escape
                self.assertTrue(e[0] * up[1] != e[1] * up[0] or e[0] * up[2] != e[2] * up[0] or e[1] * up[2] != e[2] * up[1])
                s = f.station
                flat.setdefault((s[0] - s[2] * up[0], s[1] - s[2] * up[1]), set()).add(s)
            self.assertTrue(all(len(v) == 1 for v in flat.values()))

    def test_field_counts(self):
        self.assertEqual([len(fields(make(c))) for c in (SPHERE, WEDGE, PLANE, TWICE, HAT, TORUS)],
                         [30, 102, 172, 302, 480, 1246])


if __name__ == "__main__":
    unittest.main()
