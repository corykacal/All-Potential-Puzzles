"""Checks for edge_retract.md. They share no code with the puzzle generators.

python3 -B -m unittest test_edge_retract        about 2 min, from this folder
python3 -B test_edge_retract.py --solids P LAYOUT H0 H1 V0 V1      exported plates at mid travel, pitch P in mm
python3 -B test_edge_retract.py --long          more and finer random mechanisms, about 4 min

A maze is a list of open edges between unit cells. Lengths are ticks, N to a pitch. Every configuration box that could hold a
legal pose is kept, so a pair of stations the flood leaves apart is really apart. Integer and Fraction arithmetic throughout,
except for the shapely outlines in Outlines and --solids.
"""
import itertools, json, math, pathlib, random, shutil, subprocess, sys, time, unittest
from collections import deque
from fractions import Fraction as F
import numpy as np
from scipy import ndimage as nd
HERE = pathlib.Path(__file__).resolve().parent


# ---------- mazes and the station graph ----------
def grid_edges(n):
    return [((c, r), (c + 1, r)) for r in range(n) for c in range(n - 1)] + [((c, r), (c, r + 1)) for r in range(n - 1) for c in range(n)]


def random_maze(n, rng, kind=None):
    E = grid_edges(n); kind = kind or rng.choice(["tree", "tree", "sparse", "dense", "one wall"])
    if kind == "one wall": E.remove(rng.choice(E)); return E
    if kind != "tree": return [e for e in E if rng.random() < (.45 if kind == "sparse" else .75)] or [E[0]]
    rng.shuffle(E); root = {p: p for e in E for p in e}; out = []
    def top(a):
        while root[a] != a: a = root[a]
        return a
    for a, b in E:
        if top(a) != top(b): root[top(a)] = top(b); out.append((a, b))
    return out


class Graph:
    """Legal stations of a mechanism: M[i][j] is the maze plate i (x) shares with plate j (y), None where they do not meet."""
    def __init__(self, n, M):
        self.n, self.a, self.M = n, len(M), M; self.dim = len(M) + len(M[0]); self.pairs = [(i, j) for i in range(len(M)) for j in range(len(M[0])) if M[i][j] is not None]
        self.open = {q: {frozenset(e) for e in M[q[0]][q[1]]} for q in self.pairs}; self.cells = {q: {v for e in M[q[0]][q[1]] for v in e} for q in self.pairs}
        self.label = {}; k = 0
        for s in itertools.product(range(n), repeat=self.dim):
            if s in self.label or not all(self.at(s, q) in self.cells[q] for q in self.pairs): continue
            k += 1; self.label[s] = k; todo = [s]
            while todo:
                for _, t in self.steps(todo.pop()):
                    if t not in self.label: self.label[t] = k; todo.append(t)

    def at(self, s, q): return s[q[0]], s[self.a + q[1]]

    def steps(self, s):
        for k in range(self.dim):
            for d in (-1, 1):
                t = s[:k] + (s[k] + d,) + s[k + 1:]
                if 0 <= t[k] < self.n and all(frozenset((self.at(s, q), self.at(t, q))) in self.open[q] for q in self.pairs if k in (q[0], self.a + q[1])): yield k, t

    def clicks(self, s0):
        D = {s0: 0}; q = deque([s0])
        while q:
            s = q.popleft()
            for _, t in self.steps(s):
                if t not in D: D[t] = D[s] + 1; q.append(t)
        return D

    def pushes(self, s0):
        D = {s0: 0}; q = deque([s0])
        while q:
            s = q.popleft()
            for k in range(self.dim):
                got, todo = {s}, [s]
                while todo:
                    for m, t in self.steps(todo.pop()):
                        if m == k and t not in got: got.add(t); todo.append(t)
                for t in got:
                    if t not in D: D[t] = D[s] + 1; q.append(t)
        return D


# ---------- all poses at once, as boxes one tick wide ----------
def too_far(E, ax, R2):
    """points of the lattice farther than sqrt(R2) from every open edge"""
    X, Y = np.meshgrid(ax[0], ax[1], indexing="ij"); d = np.full(X.shape, 1 << 40)
    for (c, r), (c2, r2), N in E:
        dx = np.maximum(0, np.maximum(min(c, c2) * N - X, X - max(c, c2) * N)); dy = np.maximum(0, np.maximum(min(r, r2) * N - Y, Y - max(r, r2) * N)); d = np.minimum(d, dx * dx + dy * dy)
    return d > R2


def pin_boxes(E, n, N, R, rho):
    """Boxes of pin centres that may be legal. R = slot half width, rho = pin radius, both with the corner rounding added (Lemma 1).
    A box is dropped only if all of it is strictly within rho of a single point outside the slot. Those points are sampled every half tick."""
    assert N % 2; k = math.ceil(rho) + 1; a = abs(np.arange(-2 * k, 2 * k + 1)); X, Y = np.meshgrid(a, a, indexing="ij")
    ax = np.arange(2 * (-(N // 2) - k), 2 * (n * N - N // 2 + k) - 1); O = too_far([(*e, 2 * N) for e in E], (ax, ax), 4 * F(R) ** 2)
    return ~nd.binary_dilation(O, (X + 1) ** 2 + (Y + 1) ** 2 < 4 * F(rho) ** 2, border_value=1)[2 * k:-2 * k:2, 2 * k:-2 * k:2]


def most_play(N, R, rho):
    """Largest whole number of ticks, in x and y together, for which every box that touches a wall line is sure to be dropped.
    Half a tick of sampling and one tick of box are lost against the bound of Theorem 2."""
    w = F(N, 2) - R; h = F(math.ceil(2 * w) - 1, 2); assert w > 0; e = -1
    while 2 * max(F(1, 2), e + 2 - h) ** 2 < F(rho) ** 2: e += 1
    assert e < limit(N, float(R), float(rho)); return e


def poses(M, n, N, R, rho, ex=0, ey=0):
    """Nominal poses for which every pin can be made legal by some stray of at most ex, ey ticks. Station k sits at index N//2+kN."""
    a, b = len(M), len(M[0]); V = np.ones((n * N,) * (a + b), bool)
    for i, j in itertools.product(range(a), range(b)):
        if M[i][j] is None: continue
        A = nd.binary_dilation(pin_boxes(M[i][j], n, N, R, rho), np.ones((2 * ex + 1, 2 * ey + 1), bool)); shape = [1] * (a + b); shape[i] = shape[a + j] = n * N; V &= A.reshape(shape)
    return V


def joins(G, V, N):
    """(components of the station graph that the flood joins, components it splits). Boxes that share even a corner count as joined."""
    L, _ = nd.label(V, np.ones((3,) * G.dim)); at = {s: L[tuple(N // 2 + N * x for x in s)] for s in G.label}; assert all(at.values())
    one, two = {}, {}
    for s, k in G.label.items(): one.setdefault(at[s], set()).add(k); two.setdefault(k, set()).add(at[s])
    return sum(len(v) - 1 for v in one.values()), sum(len(v) - 1 for v in two.values())


def fewest(G, V, N, s0):
    """Lower bounds from the boxes: station changes with every plate moving at once, and pushes of one plate at a time."""
    n, dim, m = G.n, G.dim, V.shape[0]; at = lambda s: tuple(N // 2 + N * x for x in s)
    S = np.zeros_like(V); S[at(s0)] = True; push, k = {s0: 0}, 0
    while True:
        k += 1; T = S.copy()
        for a in range(dim):
            v, r = np.moveaxis(V, a, 0), np.moveaxis(S, a, 0).copy()
            for i in range(1, m): r[i] |= r[i - 1] & v[i]
            for i in range(m - 2, -1, -1): r[i] |= r[i + 1] & v[i]
            T |= np.moveaxis(r, 0, a)
        for s in G.label:
            if s not in push and T[at(s)]: push[s] = k
        if (T == S).all(): break
        S = T
    rooms = np.zeros(V.shape, np.int64); digits = np.zeros(V.shape, np.int64); base = 0
    for d in itertools.product(range(n), repeat=dim):
        ix = tuple(slice(x * N, x * N + N) for x in d); L, c = nd.label(V[ix], np.ones((3,) * dim)); rooms[ix] = np.where(L, L + base, 0); digits[ix] = sum(x * n ** i for i, x in enumerate(d)); base += c
    link = {}
    for o in itertools.product((-1, 0, 1), repeat=dim):
        if o <= (0,) * dim: continue
        A = tuple(slice(max(0, -x), m - max(0, x)) for x in o); B = tuple(slice(max(0, x), m - max(0, -x)) for x in o); w = (rooms[A] > 0) & (rooms[B] > 0) & (digits[A] != digits[B])
        for x, y, p, q in np.unique(np.stack([rooms[A][w], rooms[B][w], digits[A][w], digits[B][w]]), axis=1).T.tolist():
            c = sum(p // n ** i % n != q // n ** i % n for i in range(dim)); link.setdefault(x, {})[y] = c; link.setdefault(y, {})[x] = c
    D = {int(rooms[at(s0)]): 0}; line = {0: list(D)}
    while line:
        k = min(line)
        for u in line.pop(k):
            if D[u] == k:
                for v, c in link.get(u, {}).items():
                    if D.get(v, 1 << 30) > k + c: D[v] = k + c; line.setdefault(k + c, []).append(v)
    return {s: D[int(rooms[at(s)])] for s in G.label if int(rooms[at(s)]) in D}, push


def limit(p, R, r, s=0):
    """Largest equal play in x and y for which Theorem 2 still holds (excluded itself)."""
    return p / 2 - R - s + (r + s) / math.sqrt(2)


class Mechanisms(unittest.TestCase):
    def check(self, rng, a, b, n, N, R, rho, play, counts=True):
        M = [[random_maze(n, rng) for _ in range(b)] for _ in range(a)]; G = Graph(n, M)
        if not G.label: return 0
        V = poses(M, n, N, R, rho, play, play); self.assertEqual(joins(G, V, N), (0, 0), (M, play))
        if counts:
            most = max(G.label.values(), key=list(G.label.values()).count); s0 = rng.choice([s for s in G.label if G.label[s] == most])
            self.assertEqual(fewest(G, V, N, s0), (G.clicks(s0), G.pushes(s0)), (M, play, s0))
        return len(G.label)

    def test_two_by_two(self):
        """R'=0.45, rho=0.40: play up to 0.333 pitch is allowed. The boxes use up about one tick of it, so 3/13 is the largest tried."""
        rng = random.Random(1); n, N = 3, 13; self.assertEqual(most_play(N, F(45 * N, 100), F(40 * N, 100)), 3)
        self.assertGreater(sum(self.check(rng, 2, 2, n, N, F(45 * N, 100), F(40 * N, 100), k % 4) for k in range(8)), 200)

    def test_other_sizes(self):
        rng = random.Random(2)
        for a, b, n, N in ((1, 3, 3, 13), (3, 1, 3, 13), (2, 3, 2, 9)):
            for play in (0, 2 if N == 13 else 1): self.check(rng, a, b, n, N, F(45 * N, 100), F(40 * N, 100), play, N == 13)


# ---------- the extremal examples, exact ----------
def capsule(E, z, c):
    """both points z[0], z[1] within c of one open edge: then so is the segment between them (capsules are convex)"""
    def d2(e, q):
        (x0, y0), (x1, y1) = e; return max(min(x0, x1) - q[0], 0, q[0] - max(x0, x1)) ** 2 + max(min(y0, y1) - q[1], 0, q[1] - max(y0, y1)) ** 2
    return any(all(d2(e, q) <= c * c for q in z) for e in E)


def bend(z, Rp, rho):
    """segment inside the square [0,R']^2 at a bend with corner 0, staying rho away from the wall corner (R',R')"""
    (x0, y0), (x1, y1) = z
    if not all(0 <= v <= Rp for v in (x0, y0, x1, y1)): return False
    dx, dy = x1 - x0, y1 - y0; q = dx * dx + dy * dy; t = 0 if q == 0 else min(1, max(0, F((Rp - x0) * dx + (Rp - y0) * dy) / q))
    return (x0 + t * dx - Rp) ** 2 + (y0 + t * dy - Rp) ** 2 >= rho * rho


PIN = {(0, 0): [((0, 0), (1, 0)), ((0, 0), (0, 1))], (0, 1): [((1, 0), (0, 0)), ((1, 0), (1, 1))],       # bend at (i,j)'s own corner
       (1, 0): [((0, 1), (0, 0)), ((0, 1), (1, 1))], (1, 1): [((1, 1), (0, 1)), ((1, 1), (1, 0))]}
CORNER = {(0, 0): (0, 0), (0, 1): (1, 0), (1, 0): (0, 1), (1, 1): (1, 1)}


def pinwheel(p, Rp, rho, ex, ey):
    """Poses (x0,x1,y0,y1,a0,a1,b0,b1) at the ends of straight pieces, from (p,0,0,p) to (0,p,p,0). a_i is the sideways play of x plate i,
    b_j that of y plate j, at most ey and ex. Needs (ex-w)+^2 + (ey-w)+^2 >= rho^2 with w = p/2-R'."""
    w = F(p, 2) - Rp; u, v = max(0, ex - w), max(0, ey - w); assert w > 0 and u * u + v * v >= rho * rho and ex <= F(p, 2) and ey <= F(p, 2)
    mx, my = F(p, 2) - ex, F(p, 2) - ey; k = min(F(my) / u if u else 10 ** 9, F(mx) / v if v else 10 ** 9)     # first meeting with an axis
    legs = [((p, 0), (0, p)), ((2 * mx, 0), (0, 2 * my)), ((mx + k * v, my - k * u), (mx - k * v, my + k * u)), ((mx, my), (mx, my))]  # the two pins' places in a standard bend
    legs += [(b, a) for a, b in legs[-2::-1]]; out = []
    for (x1, y1), (x2, y2) in legs:
        b, a, X, Y = F(p - x1 - x2, 2), F(p - y1 - y2, 2), F(p + x2 - x1, 2), F(p + y1 - y2, 2); out.append((p - X, X, Y, p - Y, -a, a, -b, b))
    return out


class Extremes(unittest.TestCase):
    def replay(self, path, p, Rp, rho, ex, ey):
        """every pin, every straight piece, in its own slot; pieces are cut where a pin passes the line x=R' or y=R' of its bend"""
        c = Rp - rho
        for A, B in zip(path, path[1:]):
            for i, j in PIN:
                def pin(P):
                    q = (P[i] + P[6 + j], P[2 + j] + P[4 + i]); k = CORNER[i, j]; return tuple(p - v if z else v for v, z in zip(q, k))
                P, Q = pin(A), pin(B); cuts = {F(0), F(1)}
                for a in (0, 1):
                    if P[a] != Q[a]: t = F(Rp - P[a]) / (Q[a] - P[a]); cuts |= {t} if 0 < t < 1 else set()
                cuts = sorted(cuts); at = lambda t: tuple(u + t * (v - u) for u, v in zip(P, Q))
                for s, t in zip(cuts, cuts[1:]):
                    z = (at(s), at(t)); self.assertTrue(capsule([((0, 0), (p, 0)), ((0, 0), (0, p))], z, c) or bend(z, Rp, rho), (i, j, z))
            for P in (A, B): self.assertTrue(all(abs(v) <= ey for v in P[4:6]) and all(abs(v) <= ex for v in P[6:]))

    def test_pinwheel(self):
        """Theorem 3: the play bound is sharp. 3-4-5 triangle: pitch 20, R'=6, rho=5, so w=4; play 7 in x and 8 in y is exactly too much."""
        G = Graph(2, [[PIN[i, j] for j in (0, 1)] for i in (0, 1)]); a, b = (1, 0, 0, 1), (0, 1, 1, 0)
        self.assertEqual(list(G.steps(a)), []); self.assertEqual(list(G.steps(b)), []); self.assertNotEqual(G.label[a], G.label[b])
        path = pinwheel(20, 6, 5, 7, 8); self.assertEqual((path[0][:4], path[-1][:4]), ((20, 0, 0, 20), (0, 20, 20, 0))); self.assertEqual(path[0][4:] + path[-1][4:], (0,) * 8); self.replay(path, 20, 6, 5, 7, 8)
        rng = random.Random(3); done = 0
        while done < 300:                                                       # random shapes at or just past the bound, including one-sided play
            p = 40; Rp = F(rng.randint(20, 79), 4); rho = F(rng.randint(4, int(4 * Rp)), 4); w = 20 - Rp; t = F(rng.randint(0, 20), 20); cos, sin = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
            if rng.random() < .5: cos, sin = sin, cos
            ex, ey = w + rho * cos, w + rho * sin; self.assertLessEqual(max(ex, ey), 20); self.replay(pinwheel(p, Rp, rho, ex, ey), p, Rp, rho, ex, ey); done += 1

    def test_pinwheel_below(self):
        """the same plates with R'=.45, rho=.40 stay apart at play 7/25 (bound 0.3328)"""
        M = [[PIN[i, j] for j in (0, 1)] for i in (0, 1)]; G = Graph(2, M); N = 25; V = poses(M, 2, N, F(45, 4), 10, 7, 7); self.assertEqual(joins(G, V, N), (0, 0))

    def test_thin_wall(self):
        """Two parallel lanes two cells long with the wall between them: gone as soon as R+s = p/2, a wall when R+s < p/2."""
        N = 20; U = [((0, 0), (0, 1)), ((0, 1), (0, 2)), ((1, 0), (1, 1)), ((1, 1), (1, 2)), ((0, 0), (1, 0))]; ax = (np.arange(-N, 2 * N + 1), np.arange(-N, 3 * N + 1))
        for R, rho, gone in ((F(10), F(9), True), (F(11), F(3), True), (F(199, 20), F(9), False)):
            O = np.argwhere(too_far([(*e, N) for e in U], ax, R * R)) - N; near = min(max(0, -x, x - N) ** 2 + (y - N) ** 2 for x, y in O.tolist()); self.assertEqual(near >= rho * rho, gone)

    def test_row(self):
        """One x plate and two y plates: play p/2-c in x alone passes a wall. Pitch 20, c=1, play 9."""
        detour, post = [((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1))], [((0, 0), (0, 1))]; G = Graph(2, [[detour, post]]); a, b = (0, 0, 0), (0, 1, 0); self.assertNotEqual(G.label[a], G.label[b])
        poses_ = [(0, 0, 0, 0), (10, 0, 9, -9), (10, 20, 9, -9), (0, 20, 0, 0)]                     # x, y0, b0, b1
        for P, Q in zip(poses_, poses_[1:]):
            s = lambda E: [tuple((20 * u, 20 * v) for u, v in e) for e in E]; self.assertTrue(capsule(s(detour), ((P[0] + P[2], P[1]), (Q[0] + Q[2], Q[1])), 1)); self.assertTrue(capsule(s(post), ((P[0] + P[3], 0), (Q[0] + Q[3], 0)), 1))

    def test_rule_of_thumb_alone_is_not_enough(self):
        """c + 0.293 r < p/2 holds for pitch 8, r 0.5, c 3.7, yet slots 8.4 wide leave no wall at all"""
        self.assertLess(3.7 + (1 - math.sqrt(.5)) * .5, 4); self.assertGreater(3.7 + .5, 4)


# ---------- outlines as drawn ----------
def wall_elements(E, n, over=.05):
    """Centre lines of closed edges and centres of four cells, as boxes (x0,y0,x1,y1) in pitches. Plates stop at the end stations, give or take `over`."""
    S = {frozenset(e) for e in E}; out = [(c + .5, r + .5, c + .5, r + .5) for c in range(n - 1) for r in range(n - 1)]; lo, hi = -over, n - 1 + over
    for c in range(n - 1):
        for r in range(n):
            a, b = max(lo, r - .5), min(hi, r + .5)
            if frozenset(((c, r), (c + 1, r))) not in S: out.append((c + .5, a, c + .5, b))
            if frozenset(((r, c), (r, c + 1))) not in S: out.append((a, c + .5, b, c + .5))
    return out


def margin(blocked, E, n, place):
    """largest play t, equal in x and y, for which every wall element grown by t stays inside the blocked region"""
    import shapely
    W = [place(w) for w in wall_elements(E, n)]; lo, hi = 0.0, 20.0; shapely.prepare(blocked); ok = lambda t: bool(np.all(shapely.contains_properly(blocked, shapely.box(W_[:, 0] - t, W_[:, 1] - t, W_[:, 2] + t, W_[:, 3] + t)))); W_ = np.array(W)
    if not ok(1e-6): return -1.0
    while hi - lo > 1e-4: m = (lo + hi) / 2; lo, hi = (m, hi) if ok(m) else (lo, m)
    return lo


def catch(blocked, n, place, t, over=.05):
    """H of Theorem 1 for play t, in pitches: how far from a station a crossing plate can be while this one is half way. 0.5 means a wall fails."""
    import shapely
    far = 0; lo, hi = -over, n - 1 + over
    for c in range(n - 1):
        for flip in (0, 1):
            line = place((c + .5, lo, c + .5, hi) if not flip else (lo, c + .5, hi, c + .5)); strip = shapely.box(line[0] - t, line[1] - t, line[2] + t, line[3] + t); z0, z1 = line[1 - flip], line[3 - flip]
            for q in getattr(strip.difference(blocked), "geoms", [strip.difference(blocked)]):
                if q.is_empty: continue
                a, b = (min(max((v - z0) / (z1 - z0), 0), 1) * (hi - lo) + lo for v in (q.bounds[1 - flip] - t, q.bounds[3 - flip] + t)); far = max(far, .5 if math.floor(a + .5) != math.floor(b + .5) else max(abs(v - round(v)) for v in (a, b)))
    return far


class Outlines(unittest.TestCase):
    def slot(self, E, p, R): import shapely; return shapely.union_all([shapely.LineString([(u * p, v * p) for u, v in e]).buffer(R, 64) for e in E])

    def test_softening(self):
        """Lemma 1: rounding the corners by s is the same as adding s to both radii"""
        rng = random.Random(4)
        for p, r, c, s in ((8, 2.5, .4, .7), (8, 2, .4, .7), (9.5, 2, .4, .8)):
            for _ in range(6):
                E = random_maze(4, rng); A = self.slot(E, p, r + c).buffer(s, 64).buffer(-s, 64).buffer(-r, 64); B = self.slot(E, p, r + c + s).buffer(-(r + s), 64); self.assertLess(A.hausdorff_distance(B), .01)

    def test_formula(self):
        """the play found on the drawn outline is the bound of Theorem 2, and so is the catch range H"""
        rng = random.Random(5)
        for p, r, c, s in ((8, 2.5, .4, .7), (8, 2, .4, .7), (9.5, 2, .4, .8), (8, 2.5, .4, 0), (8, 1, .2, 2.5)):
            for _ in range(6):
                E = random_maze(4, rng, "tree"); import shapely; free = self.slot(E, p, r + c + s).buffer(-(r + s), 64); blocked = shapely.box(-40, -40, 80, 80).difference(free)
                self.assertAlmostEqual(margin(blocked, E, 4, lambda w: [v * p for v in w]), limit(p, r + c, r, s), delta=.01)
                w, rho = p / 2 - r - c - s, r + s
                for t in (0, .55, .9 * limit(p, r + c, r, s)): self.assertAlmostEqual(p * catch(blocked, 4, lambda w: [v * p for v in w], t), r + c + s + t - math.sqrt(rho ** 2 - max(0, t - w) ** 2), delta=.01)


# ---------- wheels, bars and a falling marble ----------
def active(x, q, A, n):
    k, r = divmod(x, q); return ([k % n] if r < A else []) + ([(k + 1) % n] if r and q - r < A else [])


def hands(B, q=1, A=1, D=0):
    """Fewest hand moves (one part, one direction, any distance) until the marble is out, None if never. q ticks to a station, contact half
    width A, drop tolerance D. Limits are whole ticks, so this lattice is exact. q=1, A=1, D=0 is the station model."""
    n, K, J, N = B["n"], len(B["p"]), len(B["m"]), B["n"] * q; ok = [[[all((w, b) not in B["T"][i][j] for w in active(x, q, A, n)) for b in range(B["m"][j])] for x in range(N)] for i in range(K) for j in range(J)]; fits = lambda i, j, x, b: ok[i * J + j][x][b]
    def fall(th, f):
        while f < K:
            g = (th[f] + B["p"][f] * q - (th[f + 1] + B["p"][f + 1] * q if f + 1 < K else B["e"] * q)) % N
            if min(g, N - g) > D: break
            f += 1
        return f
    th, b = tuple(w * q for w in B["start"][0]), tuple(B["start"][1]); assert all(fits(i, j, th[i], b[j]) for i in range(K) for j in range(J)); s0 = (th, b, fall(th, 0)); seen = {s0}; line = [s0]; k = 0
    if s0[2] == K: return 0
    while line:
        k += 1; nxt = []
        for th, b, f0 in line:
            for i, d in itertools.product(range(K), (1, -1)):
                x, f, been = th[i], f0, set()
                while True:
                    x = (x + d) % N
                    if not all(fits(i, j, x, b[j]) for j in range(J)): break
                    t = th[:i] + (x,) + th[i + 1:]; f = fall(t, f)
                    if f == K: return k
                    if (x, f) in been: break
                    been.add((x, f)); u = (t, b, f)
                    if u not in seen: seen.add(u); nxt.append(u)
            for j, d in itertools.product(range(J), (1, -1)):
                y = b[j] + d
                while 0 <= y < B["m"][j] and all(fits(i, j, th[i], y) for i in range(K)):
                    u = (th, b[:j] + (y,) + b[j + 1:], f0); y += d
                    if u not in seen: seen.add(u); nxt.append(u)
        line = nxt


def allow(low, high, n=6):
    """table of a two-height bar: the stations a wheel may use at each height"""
    return {(w, b) for b, ok in enumerate((low, high)) for w in range(n) if w not in [v % n for v in ok]}


def chain(K, to_exit=False):
    """All wheels but the first must leave station 2 before the bar can rise, and only then can wheel 0 turn to station 0.
    The marble enters at station 0 and must leave the chain at station 1."""
    mid = [[allow((0, 1, 2), (0, 1))] for _ in range(K - (1 if to_exit else 2))]; T = [[allow((-1,), (-1, 0))]] + mid + ([] if to_exit else [[allow((1, 2), (1, 2))]])
    return dict(n=6, p=[0] * K, e=1 if to_exit else 2, m=[2], T=T, start=([5] + [2] * (K - 1), [0]))


def random_board(rng, K, n, J, m):
    while True:
        rim = rng.random() < .5; q = rng.choice((.25, .4, .5)); solid = [rng.randrange(1, 2 ** n - 1) for _ in range(K)]; site = [rng.randrange(n) for _ in range(J)]
        T = [[{(w, b) for w in range(n) for b in range(m) if (t >> b & 1 and solid[i] >> (site[j] - w) % n & 1 if rim else rng.random() < q)} for j in range(J) for t in [rng.randrange(2 ** m)]] for i in range(K)]
        good = [(w, b) for w in itertools.product(range(n), repeat=K) for b in itertools.product(range(m), repeat=J) if all((w[i], b[j]) not in T[i][j] for i in range(K) for j in range(J))]; p = [rng.randrange(n) for _ in range(K)]
        if good:
            w, b = rng.choice(good)
            if (w[0] + p[0] - w[1] - p[1]) % n: return dict(n=n, p=p, e=rng.randrange(n), m=[m] * J, T=T, start=(w, b))


class Drops(unittest.TestCase):
    def test_sharp_boards(self):
        """(K-1)d = 2a-1 or Kd = a saves a hand move; two wheels at d = 2a-1 open a route that stations do not have. a = A/q, d = D/q."""
        for K, ex, q, A, D, want in ((2, 0, 4, 3, 2, (None, 4)), (2, 0, 16, 12, 7, (None, None)), (3, 0, 8, 6, 2, (6, 5)), (3, 0, 16, 12, 3, (6, 6)), (4, 0, 12, 9, 2, (7, 6)), (4, 0, 12, 9, 1, (7, 7)),
                                     (2, 1, 20, 18, 9, (4, 3)), (2, 1, 20, 18, 8, (4, 4)), (3, 1, 10, 9, 3, (5, 4)), (3, 1, 20, 18, 5, (5, 5)),
                                     (4, 1, 9, 8, 1, (6, 6)), (4, 1, 9, 8, 2, (6, 5))):              # the last: four wheels, 3d = 2/3 < 2a-1 = 7/9 and still one move saved
            B = chain(K, ex); self.assertEqual((hands(B), hands(B, q, A, D)), want, (K, ex, q, A, D))

    def test_random_boards(self):
        """a = 3/4: with two wheels nothing changes for d < 3/8, where the first savings show, and routes appear only from d = 1/2; with three wheels nothing changes for d < 1/4"""
        rng = random.Random(6); new = saved = 0
        for _ in range(90):
            B = random_board(rng, 2, 5, rng.choice((1, 2)), 3); s = hands(B); self.assertEqual(hands(B, 16, 12, 5), s); o = hands(B, 8, 6, 3); self.assertEqual(o is None, s is None); saved += o != s; o = hands(B, 8, 6, 4); new += s is None and o is not None
        for _ in range(12): B = random_board(rng, 3, 4, 1, 2); self.assertEqual(hands(B, 8, 6, 1), hands(B))
        self.assertGreater(new, 0); self.assertGreater(saved, 0)

    def test_real_format(self):
        """Lantern boards with real rims and teeth that save a hand move at d = 1/4 station: three wheels 7 to 6, four wheels 10 to 9. offstation.js agrees."""
        three = dict(n=6, m=3, sites=[0, 2, 4], solid=[35, 40, 40], teeth=[[4, 1, 5], [1, 5, 5], [5, 6, 2]], pocket=[1, 4, 0], exit=3, start=dict(w=[0] * 3, b=[0] * 3))
        four = dict(n=6, m=3, sites=[0, 2, 4], solid=[42, 9, 36, 46], teeth=[[1, 3, 6], [2, 5, 5], [6, 6, 2], [3, 2, 3]], pocket=[0, 5, 1, 1], exit=3, start=dict(w=[0] * 4, b=[0] * 3))
        js = "const{search:s}=require(process.argv[1]),L=JSON.parse(process.argv[2]);console.log(JSON.stringify([s(L,'1','0').hands,s(L,'3/4','0').hands,s(L,'3/4','1/4').hands]))"
        for L, want in ((three, [7, 7, 6]), (four, [10, 10, 9])):
            T = [[{(w, b) for w in range(6) for b in range(3) if L["teeth"][i][j] >> b & 1 and L["solid"][i] >> (L["sites"][j] - w) % 6 & 1} for j in range(3)] for i in range(len(L["solid"]))]; B = dict(n=6, p=L["pocket"], e=L["exit"], m=[3] * 3, T=T, start=(L["start"]["w"], L["start"]["b"]))
            self.assertEqual([hands(B), hands(B, 4, 3, 0), hands(B, 4, 3, 1)], want)
            if shutil.which("node"): self.assertEqual(json.loads(subprocess.check_output(["node", "-e", js, str(HERE / "offstation.js"), json.dumps(L)])), want)


# ---------- exported solids ----------
def section(path, z):
    import manifold3d as m3, shapely
    raw = np.fromfile(path, np.uint8)[84:].reshape(-1, 50)[:, 12:48].copy().view("<f4").reshape(-1, 3); v, k = np.unique(raw.round(5), axis=0, return_inverse=True); body = m3.Manifold(m3.Mesh(v.astype(np.float32), k.reshape(-1, 3).astype(np.uint32)))
    if z is None: return body.bounding_box()
    out = shapely.Polygon()
    for q in sorted((shapely.Polygon(q) for q in body.slice(z).to_polygons() if len(q) > 2), key=lambda q: -q.area): out = out.symmetric_difference(shapely.make_valid(q))
    return out


def solids(p, layout, h, v, play=.55):
    """Pin and slot outlines at mid height of each h plate, read from the STLs (plates at mid travel). Clearance of open lanes, play the walls allow."""
    import shapely
    L = json.load(open(layout)); n = L["n"]; worst, reach = 1e9, 0
    for i in (0, 1):
        box = section(h[i], None); zs = [box[2] + f * 2.5 for f in (.3, 1)]
        for j in (0, 1):
            for z in zs:
                plate, pins = section(h[i], z), section(v[j], z); E = [tuple(map(tuple, e)) for e in L["mazes"][f"h{i}v{j}"]["edges"]]
                pin = [q for q in getattr(pins, "geoms", [pins]) if (q.centroid.y > 0) == (i == 0) and q.area < 60][0]; x, y = pin.centroid.x, pin.centroid.y; r = max(math.dist((x, y), q) for q in pin.exterior.coords)
                place = lambda w: [x + (w[0] - (n - 1) / 2) * p, y - (w[3] - (n - 1) / 2) * p, x + (w[2] - (n - 1) / 2) * p, y - (w[1] - (n - 1) / 2) * p]
                lanes = [shapely.LineString([place((*a, *a))[:2], place((*b, *b))[:2]]) for a, b in E]; clear = min(plate.distance(q) for q in lanes) - r
                inner = min(math.dist((x, y), q) for q in pin.exterior.coords) * math.cos(math.pi / 64); wall = plate.buffer(inner, 64); t = margin(wall, E, n, place); worst = min(worst, t); reach = max(reach, p * catch(wall, n, place, play))
                print(f"h{i} v{j} z={z:.2f}: pin {2 * r:.2f} mm, open lanes clear by {clear:.2f} mm, walls hold with play up to {t:.2f} mm in x and y together")
    print(f"smallest allowed play {worst:.2f} mm. With play {play} mm clicks may be counted with any catch range from {reach:.2f} mm")
    return worst


def long():
    rng = random.Random(77); T = Mechanisms(); t0 = time.time(); done = stations = 0; gap = []
    while time.time() - t0 < 240:
        N = rng.choice((13, 15, 17)); w = F(rng.choice((3, 5, 8, 12)), 100); rho = F(rng.choice((15, 25, 35, 40)), 100); R = F(1, 2) - w
        if rho > R or (play := most_play(N, R * N, rho * N)) < 0: continue
        stations += T.check(rng, 2, 2, 3, N, R * N, rho * N, play, N == 13); done += 1; gap.append(limit(N, float(R * N), float(rho * N)) - play)
    print(f"{done} random 2x2 mechanisms on 3x3 mazes, play {min(gap):.1f} to {max(gap):.1f} ticks under the bound (13 to 17 ticks to a pitch), {stations} legal stations.")
    print(f"Boxes join what the graph joins, and for 13 ticks the click and push counts agree as well. {time.time() - t0:.0f} s")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--solids"]: solids(float(sys.argv[2]), sys.argv[3], sys.argv[4:6], sys.argv[6:8])
    elif sys.argv[1:2] == ["--long"]: long()
    else: unittest.main()
