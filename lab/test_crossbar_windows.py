"""Brute-force checks for research/universal/crossbar_windows.md. Standard library only.

The grid solver knows only integer cells. The physical side never uses the rounding lemma: it tests a
point against the rectangles that are actually cut, on the exact subdivision of each axis at every
rectangle edge i-e, i+e. Membership is constant on each product of open intervals and edge points, so a
search over those products decides continuous motion exactly, with any number of bars moving together.
The chamfered pin is tested separately on a uniform grid of 1/20 pitch.
"""
import itertools, random, unittest
from collections import deque
from fractions import Fraction as Q

E0 = Q(7, 80)                                   # (6 - 4.6)/2/8, the slack of the first printed parts


# ---- the cut window -------------------------------------------------------------------------------
def rectangles(A, e, bad_fill=False):
    """Rectangles (x0,x1,y0,y1) cut for the free cells A."""
    R = []
    for (i, j) in A:
        R.append((i-e, i+e, j-e, j+e))
        if (i+1, j) in A: R.append((i-e, i+1+e, j-e, j+e))
        if (i, j+1) in A: R.append((i-e, i+e, j-e, j+1+e))
        if {(i+1, j), (i, j+1), (i+1, j+1)} <= A: R.append((i, i+1, j, j+1))
        if bad_fill and (i+1, j+1) in A: R.append((i, i+1, j, j+1))      # deliberately wrong cut
    return R


def inside(R, x, y):
    return any(a <= x <= b and c <= y <= d for a, b, c, d in R)


def studs_clear(A, m, r, x, y):
    return not any(abs(x-i) < r and abs(y-j) < r for i in range(m) for j in range(m) if (i, j) not in A)


# ---- exact subdivision ----------------------------------------------------------------------------
class Physical:
    """Strata of one axis: even index = edge point, odd index = open interval between edge points."""
    def __init__(self, P, e, bad_fill=False):
        nx, ny, m, rules = P
        self.n, self.nx, self.m = nx+ny, nx, m
        cuts = sorted(v for i in range(m) for v in (i-e, i+e))
        pts = [cuts[0]]
        for a, b in zip(cuts, cuts[1:]): pts += [(a+b)/2, b]
        self.pts, self.N = pts, len(pts)
        self.seat = {i: 4*i+1 for i in range(m)}
        # masks[k][l][s]: strata allowed on axis k when axis l is in stratum s
        self.masks = [[None]*self.n for _ in range(self.n)]
        for i in range(nx):
            for j in range(ny):
                A = rules[i*ny+j]
                if A is None: continue
                R = rectangles(A, e, bad_fill)
                T = [[inside(R, x, y) for y in pts] for x in pts]
                self.masks[i][nx+j] = [sum(1 << a for a in range(self.N) if T[a][b]) for b in range(self.N)]
                self.masks[nx+j][i] = [sum(1 << b for b in range(self.N) if T[a][b]) for a in range(self.N)]

    def allowed(self, s, k):
        M = (1 << self.N)-1
        for l, t in enumerate(self.masks[k]):
            if t: M &= t[s[l]]
        return M

    def legal(self, s):
        return all(self.allowed(s, k) >> s[k] & 1 for k in range(self.nx))

    def components(self):
        """Connectivity with simultaneous motion. A stratum and any face of it, of any codimension, touch."""
        L = {s for s in itertools.product(range(self.N), repeat=self.n) if self.legal(s)}
        up = {s: s for s in L}
        def find(a):
            while up[a] != a: up[a] = up[up[a]]; a = up[a]
            return a
        for s in L:
            for f in itertools.product(*[(c,) if c % 2 == 0 else (c-1, c, c+1) for c in s]):
                if f in L: up[find(f)] = find(s)
        return find

    def pushes(self, home):
        """Fewest pushes when a push moves one bar and may stop it in any stratum."""
        s = tuple(self.seat[v] for v in home); D = {s: 0}; q = deque([s])
        while q:
            s = q.popleft()
            for k in range(self.n):
                M = self.allowed(s, k)
                for st in (-1, 1):
                    c = s[k]+st
                    while 0 <= c < self.N and M >> c & 1:
                        t = s[:k]+(c,)+s[k+1:]
                        if t not in D: D[t] = D[s]+1; q.append(t)
                        c += st
        return D


# ---- grid solver ----------------------------------------------------------------------------------
def grid_ok(P, s):
    nx, ny, m, rules = P
    return all(rules[i*ny+j] is None or (s[i], s[nx+j]) in rules[i*ny+j] for i in range(nx) for j in range(ny))


def grid_pushes(P, home):
    n, m = P[0]+P[1], P[2]; D = {home: 0}; q = deque([home])
    while q:
        s = q.popleft()
        for k in range(n):
            for st in (-1, 1):
                c = s[k]+st
                while 0 <= c < m:
                    t = s[:k]+(c,)+s[k+1:]
                    if not grid_ok(P, t): break
                    if t not in D: D[t] = D[s]+1; q.append(t)
                    c += st
    return D


def random_puzzle(R, nx, ny, m, blank=.1):
    d = R.uniform(.5, .9); cells = list(itertools.product(range(m), repeat=2))
    return nx, ny, m, [None if R.random() < blank else {c for c in cells if R.random() < d} for _ in range(nx*ny)]


# ---- connected windows ----------------------------------------------------------------------------
def anchored(A, m):
    F = set(itertools.product(range(m), repeat=2))-A
    q = [c for c in F if min(c) == 0 or max(c) == m-1]; seen = set(q)
    while q:
        x, y = q.pop()
        for c in itertools.product((x-1, x, x+1), (y-1, y, y+1)):
            if c in F and c not in seen: seen.add(c); q.append(c)
    return seen == F


def plate_pieces(A, m):
    """Pieces of material left by a lane of 6 in a pitch of 8, by flood fill of 1 mm pixels."""
    lo, hi = -5, 8*(m-1)+5                      # includes a 2 mm frame ring
    cut = set()
    for a, b, c, d in rectangles(A, Q(3, 8)):
        cut |= {(x, y) for x in range(int(8*a), int(8*b)) for y in range(int(8*c), int(8*d))}
    left = {(x, y) for x in range(lo, hi) for y in range(lo, hi)}-cut; k = 0
    while left:
        k += 1; q = [left.pop()]
        while q:
            x, y = q.pop()
            for c in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
                if c in left: left.remove(c); q.append(c)
    return k


def loops(A):
    """First Betti number of the complex of free cells, unit edges and full 2x2 blocks."""
    up = {a: a for a in A}
    def find(a):
        while up[a] != a: a = up[a]
        return a
    edges = [(a, b) for a in A for b in ((a[0]+1, a[1]), (a[0], a[1]+1)) if b in A]
    for a, b in edges: up[find(a)] = find(b)
    faces = sum({(i+1, j), (i, j+1), (i+1, j+1)} <= A for i, j in A)
    return len({find(a) for a in A})-(len(A)-len(edges)+faces)


STAIR = {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)}

# The three generated designs in /tmp/fd: nx, ny, m, home, far, gem bar, pushes, states, tables[u*m+v].
DESIGNS = {
    'f1': (2, 2, 5, '2222', '0114', None, 45, 228, [
        '0101111011101111101011111',
        '1111111110111010101111110',
        '0101111011101111110111011',
        '1111011011001011111110111',
    ]),
    'd1': (2, 2, 4, '0000', '3103', 1, 24, 75, [
        '1101011111101011',
        '1110011011111011',
        '1011110111110001',
        '1110110110111111',
    ]),
    'd2': (3, 2, 4, '00000', '03202', 1, 30, 216, [
        '1110011111111111',
        '1111001111111111',
        '1011110101111111',
        '1110011111011011',
        '1101111110100111',
        '1100101011101011',
    ]),
}


class Tests(unittest.TestCase):
    def test_opening_is_complement_of_studs(self):
        R = random.Random(1)
        for e in (Q(1, 1000), E0, Q(1, 3), Q(49, 100)):
            for _ in range(25):
                m = R.choice((2, 3, 4)); A = random_puzzle(R, 1, 1, m, 0)[3][0]; rect = rectangles(A, e)
                v = sorted({i+s for i in range(m) for s in (-e, e)}); v += [(a+b)/2 for a, b in zip(v, v[1:])]
                for x in v:
                    for y in v: self.assertEqual(inside(rect, x, y), studs_clear(A, m, 1-e, x, y))

    def test_reachability_with_simultaneous_motion(self):
        R = random.Random(2); split = 0
        for nx, ny, m, count in ((1, 1, 4, 150), (1, 2, 3, 120), (2, 1, 3, 120), (1, 2, 4, 25), (2, 2, 2, 60), (2, 2, 3, 12)):
            for _ in range(count):
                P = random_puzzle(R, nx, ny, m); W = Physical(P, R.choice((Q(1, 50), E0, Q(2, 5)))); find = W.components()
                S = [s for s in itertools.product(range(m), repeat=nx+ny) if grid_ok(P, s)]
                label, roots = {}, {}
                for s in S:
                    if s not in label:
                        for t in grid_pushes(P, s): label[t] = s
                for s in S:
                    r = find(tuple(W.seat[v] for v in s))
                    self.assertEqual(roots.setdefault(r, label[s]), label[s])
                self.assertEqual(len(roots), len(set(label.values()))); split += len(roots) > 1
        self.assertGreater(split, 50)            # the comparison was not vacuous

    def test_push_counts_with_stops_anywhere(self):
        R = random.Random(3); deep = 0
        for nx, ny, m, count in ((1, 1, 5, 80), (1, 2, 4, 60), (2, 2, 3, 60), (2, 2, 4, 12), (1, 3, 3, 30)):
            for _ in range(count):
                P = random_puzzle(R, nx, ny, m); W = Physical(P, E0)
                S = [s for s in itertools.product(range(m), repeat=nx+ny) if grid_ok(P, s)]
                for h in R.sample(S, min(2, len(S))):
                    G = grid_pushes(P, h); D = W.pushes(h)
                    got = {s: D[t] for s in S if (t := tuple(W.seat[v] for v in s)) in D}
                    self.assertEqual(got, G); deep = max(deep, max(G.values()))
        self.assertGreater(deep, 6)

    def test_checker_catches_a_wrong_cut(self):
        P = (1, 1, 2, [{(0, 0), (1, 1)}])
        for wrong in (False, True):
            W = Physical(P, E0, wrong); f = W.components()
            self.assertEqual(f((1, 1)) == f((5, 5)), wrong)
            self.assertEqual((5, 5) in W.pushes((0, 0)), wrong)
        self.assertNotIn((1, 1), grid_pushes(P, (0, 0)))

    def test_slack_of_half_a_pitch_fails(self):
        A = {(0, 0), (1, 1)}; h = Q(1, 2)
        for e, want in ((h, True), (Q(499, 1000), False)):
            R = rectangles(A, e)
            path = [(h*t/50, Q(0)) for t in range(51)]+[(h, Q(t, 100)) for t in range(101)]+[(h+h*t/50, Q(1)) for t in range(51)]
            self.assertEqual(all(inside(R, x, y) for x, y in path), want)

    def test_staircase_two_hands(self):
        P = (1, 1, 3, [STAIR]); e = E0
        self.assertEqual(grid_pushes(P, (0, 0))[2, 2], 4)
        self.assertEqual(Physical(P, e).pushes((0, 0))[9, 9], 4)
        X = [0, 1-e, 1+e, 2-e, 2]; Y = [0, e, 1-e, 1+e, 2]; R = rectangles(STAIR, e)
        for k in range(4):
            self.assertTrue(X[k] < X[k+1] and Y[k] < Y[k+1])
            for t in range(101):
                self.assertTrue(inside(R, X[k]+(X[k+1]-X[k])*Q(t, 100), Y[k]+(Y[k+1]-Y[k])*Q(t, 100)))

    def test_travel_can_be_shorter_off_grid(self):
        A = set(itertools.product(range(3), repeat=2))-{(1, 1)}; R = rectangles(A, E0)
        path = [(Q(0), Q(1)), (Q(0), E0), (Q(2), E0), (Q(2), Q(1))]; cost = 0
        for (a, b), (c, d) in zip(path, path[1:]):
            cost += abs(c-a)+abs(d-b)
            for t in range(101): self.assertTrue(inside(R, a+(c-a)*Q(t, 100), b+(d-b)*Q(t, 100)))
        self.assertEqual(cost, 4-2*E0)

    def test_chamfered_pin(self):
        """Pin corners are cut: (r,.38r),(.72r,.72r),(.38r,r). Uniform grid, diagonal steps allowed."""
        # Scaled by 2000 per pitch: wall half-width 1250, r 575, step 100.
        r, k, c = 575, 218.5, 414; w = 1250
        def hit(dx, dy):                         # open Minkowski sum of wall square and pin
            dx, dy = max(0, abs(dx)-w), max(0, abs(dy)-w)
            if dx > dy: dx, dy = dy, dx
            return dy < r and (c-k)*(dy-r)+(r-c)*(dx-k) < 0 if dx > k else dy < r
        rnd = random.Random(4); U = 20
        for nx, ny, m, count in ((1, 1, 3, 30), (1, 1, 4, 12), (1, 2, 2, 12)):
            n = nx+ny; lim = range(-1, (m-1)*U+2)
            for _ in range(count):
                P = random_puzzle(rnd, nx, ny, m, 0)
                T = [{(x, y) for x in lim for y in lim if not any(hit(100*x-2000*i, 100*y-2000*j)
                      for i in range(m) for j in range(m) if (i, j) not in A)} for A in P[3]]
                ok = lambda s: all((s[i], s[nx+j]) in T[i*ny+j] for i in range(nx) for j in range(ny))
                S = [s for s in itertools.product(range(m), repeat=n) if grid_ok(P, s)]
                if not S: continue
                h = rnd.choice(S); G = grid_pushes(P, h); start = tuple(U*v for v in h)
                seen = {start}; q = [start]
                while q:
                    s = q.pop()
                    for d in itertools.product((-1, 0, 1), repeat=n):
                        t = tuple(a+b for a, b in zip(s, d))
                        if t not in seen and ok(t): seen.add(t); q.append(t)
                self.assertEqual({s for s in S if tuple(U*v for v in s) in seen}, set(G))
                D = {start: 0}; q = deque([start])
                while q:
                    s = q.popleft()
                    for a in range(n):
                        for st in (-1, 1):
                            t = s
                            while ok(t := t[:a]+(t[a]+st,)+t[a+1:]):
                                if t not in D: D[t] = D[s]+1; q.append(t)
                self.assertEqual({s: D[tuple(U*v for v in s)] for s in G}, G)

    def test_one_piece_windows(self):
        for m, want in ((2, 16), (3, 511)):
            n = 0
            for bits in range(1 << m*m):
                A = {(i, j) for i in range(m) for j in range(m) if bits >> i*m+j & 1}; n += anchored(A, m)
                self.assertEqual(anchored(A, m), plate_pieces(A, m) == 1)
                self.assertEqual(plate_pieces(A, m), 1+loops(A))
            self.assertEqual(n, want)
        n = 0
        for bits in range(1 << 16):
            A = {(i, j) for i in range(4) for j in range(4) if bits >> i*4+j & 1}; a = anchored(A, 4); n += a
            self.assertEqual(a, loops(A) == 0)
        self.assertEqual(n, 64943)
        R = random.Random(5)
        for _ in range(60):
            A = random_puzzle(R, 1, 1, 5, 0)[3][0]; self.assertEqual(plate_pieces(A, 5), 1+loops(A))

    def test_crossbar_78_tables(self):
        rows = ('02 14 20 23 24 30 34 42', '00 03 22 23 24 31 43', '03 04 11 21 22 23 31 42', '00 01 10 12 13 23 31 41')
        full = set(itertools.product(range(5), repeat=2)); T = [full-{(int(a), int(b)) for a, b in r.split()} for r in rows]
        self.assertEqual([anchored(A, 5) for A in T], [True]*4)
        D = grid_pushes((2, 2, 5, T), (1, 4, 3, 0))
        self.assertEqual((len(D), D[2, 1, 2, 1]), (139, 57))
        self.assertEqual(Physical((2, 2, 5, T), E0).pushes((1, 4, 3, 0))[tuple(4*v+1 for v in (2, 1, 2, 1))], D[2, 1, 2, 1])

    def test_generated_designs(self):
        for name, (nx, ny, m, home, far, gem, depth, states, tables) in DESIGNS.items():
            P = (nx, ny, m, [{(u, v) for u in range(m) for v in range(m) if t[u*m+v] == '1'} for t in tables])
            home = tuple(map(int, home)); G = grid_pushes(P, home); W = Physical(P, E0)
            self.assertEqual(len(G), states); self.assertTrue(all(anchored(A, m) for A in P[3]))
            D = W.pushes(home)
            self.assertEqual({s: D[tuple(W.seat[v] for v in s)] for s in G}, G)
            self.assertEqual(sum(all(c % 4 == 1 for c in s) for s in D), states)
            if gem is None:
                self.assertEqual(max(G.values()), depth); self.assertEqual(G[tuple(map(int, far))], depth)
            else:                                # count the drawer as open as soon as it leaves seat m-2
                self.assertEqual(min(d for s, d in D.items() if s[nx+gem] > 4*(m-2)+2), depth)
                self.assertEqual(min(d for s, d in G.items() if s[nx+gem] == m-1), depth)


if __name__ == '__main__': unittest.main()
