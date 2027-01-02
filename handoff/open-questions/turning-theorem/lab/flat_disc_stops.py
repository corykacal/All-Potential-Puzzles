"""Useful stops of flat twisty puzzles made of overlapping discs, in exact arithmetic.

A layout is a list of discs (center, radius) in the plane. The pieces are what the circles cut.
Disc i can turn when no piece crosses its circle, and then it can turn by any angle. After such a
turn another disc j can turn only at certain angles, the useful stops. They are read from the
centers: some circle with the radius of j must be carried onto the circle of j.

Numbers live in the field of rational combinations of the powers of an N-th root of unity. It
holds the points of the square and triangular lattices, all regular polygons and the square roots
of 2, 3 and 5. Equality is decided exactly. The sign of a number known to be nonzero is read from
60 digits, and the program stops if they do not decide it.

    python -B lab/flat_disc_stops.py            the examples of research/universal/flat_disc_stops.md
    python -B lab/flat_disc_stops.py --check    the searches behind its computed claims

See research/universal/flat_disc_stops.md for the statements.
"""

import itertools
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
from functools import lru_cache
from math import atan2, gcd, pi, tan

getcontext().prec = 60
TINY = Decimal(10) ** -40


# ---------------------------------------------------------------- numbers

def _cyclotomic(n):
    """Coefficients of the n-th cyclotomic polynomial, constant term first."""
    poly = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            q, rest = _cyclotomic(d), poly[:]
            out = [0] * (len(poly) - len(q) + 1)
            for k in range(len(out) - 1, -1, -1):
                out[k] = rest[k + len(q) - 1]
                for j, c in enumerate(q):
                    rest[k + j] -= out[k] * c
            poly = out
    return poly


def _pi():
    """Machin's formula with 60 digits."""
    def arctan_inverse(x):
        power = total = Decimal(1) / x
        n, sign = 1, 1
        while power > Decimal(10) ** -58:
            power /= x * x
            n += 2
            sign = -sign
            total += sign * power / n
        return total
    return 4 * (4 * arctan_inverse(5) - arctan_inverse(239))


def _cos_sin(x):
    cos = term = Decimal(1)
    n = 0
    while abs(term) > Decimal(10) ** -58:
        n += 2
        term *= -x * x / (n * (n - 1))
        cos += term
    sin = term = x
    n = 1
    while abs(term) > Decimal(10) ** -58:
        n += 2
        term *= -x * x / (n * (n - 1))
        sin += term
    return cos, sin


class Plane:
    """Complex numbers with exact coordinates in the N-th cyclotomic field, N a multiple of 4."""

    def __init__(self, n):
        assert n % 4 == 0
        self.n = n
        self.phi = _cyclotomic(n)
        self.deg = len(self.phi) - 1
        self.powers = []
        row = [0] * self.deg
        row[0] = 1
        for _ in range(n):
            self.powers.append(tuple(row))
            top = row[-1]
            row = [0] + row[:-1]
            row = [a - top * c for a, c in zip(row, self.phi)]
        turn = 2 * _pi()
        self.digits = [_cos_sin(turn * k / n) for k in range(self.deg)]
        self.i = self.root(4)

    def root(self, k, power=1):
        """The point at power/k of a full turn."""
        assert self.n % k == 0
        return P(self, self.powers[(self.n // k * power) % self.n])

    def __call__(self, x, y=0):
        """The point with rational coordinates x and y."""
        return P(self, (F(x),) + (0,) * (self.deg - 1)) + self.i * F(y)


class P:
    """A point of the plane, or a turn when its length is one."""

    __slots__ = ("plane", "c")

    def __init__(self, plane, c):
        self.plane, self.c = plane, tuple(c)

    def _lift(self, other):
        return other if isinstance(other, P) else P(self.plane, (F(other),) + (0,) * (self.plane.deg - 1))

    def __add__(self, other):
        return P(self.plane, [a + b for a, b in zip(self.c, self._lift(other).c)])

    def __sub__(self, other):
        return P(self.plane, [a - b for a, b in zip(self.c, self._lift(other).c)])

    def __neg__(self):
        return P(self.plane, [-a for a in self.c])

    def __mul__(self, other):
        if not isinstance(other, P):
            return P(self.plane, [a * other for a in self.c])
        out = [0] * self.plane.deg
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(other.c):
                    if b:
                        for k, w in enumerate(self.plane.powers[(i + j) % self.plane.n]):
                            if w:
                                out[k] += a * b * w
        return P(self.plane, out)

    __radd__, __rmul__ = __add__, __mul__

    def __eq__(self, other):
        return self.c == self._lift(other).c

    def __hash__(self):
        return hash(self.c)

    def conj(self):
        out = [0] * self.plane.deg
        for i, a in enumerate(self.c):
            if a:
                for k, w in enumerate(self.plane.powers[-i % self.plane.n]):
                    out[k] += a * w
        return P(self.plane, out)

    def norm(self):
        """Squared length, a real number of the field."""
        return self * self.conj()

    def sign(self):
        """Sign of a real number of the field."""
        assert self == self.conj()
        if not any(self.c):
            return 0
        v = sum(Decimal(F(a).numerator) / Decimal(F(a).denominator) * self.plane.digits[k][0]
                for k, a in enumerate(self.c) if a)
        assert abs(v) > TINY, "sixty digits do not decide the sign"
        return 1 if v > 0 else -1

    def inverse(self):
        return P(self.plane, _inverse(self.plane.n, self.c))

    def __truediv__(self, other):
        return self * (1 / F(other)) if not isinstance(other, P) else self * other.inverse()

    def xy(self):
        """Approximate coordinates, for printing only."""
        x = sum(float(a) * float(self.plane.digits[k][0]) for k, a in enumerate(self.c))
        y = sum(float(a) * float(self.plane.digits[k][1]) for k, a in enumerate(self.c))
        return x, y


@lru_cache(maxsize=None)
def _inverse(order, c):
    plane = Plane(order)
    p, n = P(plane, c), plane.deg
    unit = [P(plane, [1 if j == k else 0 for j in range(n)]) for k in range(n)]
    columns = [(p * u).c for u in unit]
    rows = [[F(columns[j][i]) for j in range(n)] + [F(1 if i == 0 else 0)] for i in range(n)]
    for col in range(n):
        pivot = next(r for r in range(col, n) if rows[r][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        w = rows[col][col]
        rows[col] = [a / w for a in rows[col]]
        for r in range(n):
            if r != col and rows[r][col]:
                w = rows[r][col]
                rows[r] = [a - w * b for a, b in zip(rows[r], rows[col])]
    return tuple(rows[i][n] for i in range(n))


def degrees(turn):
    x, y = turn.xy()
    return atan2(y, x) * 180 / pi


# ---------------------------------------------------------------- layouts and stops

class Layout:
    """Discs in the plane. No disc lies inside another."""

    def __init__(self, plane, discs):
        self.plane = plane
        self.c = [p if isinstance(p, P) else plane(*p) for p, _ in discs]
        self.r = [r if isinstance(r, P) else plane(r) for _, r in discs]
        self.m = len(discs)
        self.dist = [[(a - b).norm() for b in self.c] for a in self.c]
        self.near = []
        for i in range(self.m):
            row = []
            for j in range(self.m):
                if i != j:
                    d, s, t = self.dist[i][j], self.r[i] + self.r[j], self.r[i] - self.r[j]
                    assert (d - t * t).sign() > 0, "one disc lies inside another"
                    if (d - s * s).sign() < 0:
                        row.append(j)
            self.near.append(row)

    def rings(self, i):
        """Neighbors of i, grouped by distance and radius."""
        out = {}
        for j in self.near[i]:
            out.setdefault((self.dist[i][j], self.r[j]), []).append(j)
        return list(out.values())

    def turn(self, i, k, j):
        """The turn of disc i that carries center k to center j."""
        return (self.c[j] - self.c[i]) / (self.c[k] - self.c[i])

    def stops(self, i):
        """From the start: every useful stop of disc i with the neighbors that can turn there."""
        out = {}
        for ring in self.rings(i):
            for k in ring:
                for j in ring:
                    out.setdefault(self.turn(i, k, j), set()).add(j)
        return out

    def regular(self, i):
        """Turns of disc i after which every neighbor can turn. The picture is then as before."""
        return [t for t, free in self.stops(i).items() if len(free) == len(self.near[i])]

    def order(self, i):
        return len(self.regular(i)) if self.near[i] else 0

    def clean(self):
        """No useful stop leaves a neighbor blocked."""
        return all(len(free) == len(self.near[i]) for i in range(self.m) for free in self.stops(i).values())

    def connected(self):
        seen, todo = {0}, [0]
        while todo:
            for j in self.near[todo.pop()]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return len(seen) == self.m

    def share(self, i, j, k):
        """Do three discs, each two of which overlap, share a point strictly inside all of them?"""
        for a, b, t in ((i, j, k), (i, k, j), (j, k, i)):
            d = self.dist[a][b]
            e = self.c[b] - self.c[a]
            along = (d + self.r[a] * self.r[a] - self.r[b] * self.r[b]) / (d * 2)
            tall = self.r[a] * self.r[a] / d - along * along     # squared height over d
            foot = self.c[a] + e * along - self.c[t]
            up = e * self.plane.i
            # crossing points are foot + up * (+-)sqrt(tall), seen from center t
            base = foot.norm() + d * tall - self.r[t] * self.r[t]
            slope = foot * up.conj() + foot.conj() * up
            signs = [_sign_root(base, slope, tall), _sign_root(base, -slope, tall)]
            if min(signs) < 0 or signs == [0, 0]:
                return True
        return False

    def loose(self):
        """No point lies strictly inside three discs. Then the pieces are plates and lenses."""
        for i in range(self.m):
            for j, k in itertools.combinations([j for j in self.near[i] if j > i], 2):
                if k in self.near[j] and self.share(i, j, k):
                    return False
        return True

    def mobile(self):
        """Overlapping pairs in which each disc has a stop other than zero that frees the other."""
        def moves(i, j):
            return any(k != j and self.dist[i][k] == self.dist[i][j] and self.r[k] == self.r[j]
                       for k in self.near[i])
        return [(i, j) for i in range(self.m) for j in self.near[i] if i < j and moves(i, j) and moves(j, i)]


def _sign_root(a, b, t):
    """Sign of a + b sqrt(t) for real a, b and t > 0."""
    sa, sb = a.sign(), b.sign()
    if sa == sb or sb == 0:
        return sa
    if sa == 0:
        return sb
    return sa * (a * a - b * b * t).sign()


# ---------------------------------------------------------------- positions of a loose layout

class Machine:
    """A loose layout as plates with notches and lenses that sit in them.

    A position is the turn of every plate since the start and the lens in every notch. A lens has
    two rims. We also keep which of them lies on the rim of the plate.
    """

    def __init__(self, layout, only_regular=False):
        assert layout.loose()
        self.L = layout
        self.lens = {}
        for i in range(layout.m):
            for j in layout.near[i]:
                if i < j:
                    self.lens[i, j] = self.lens[j, i] = len(self.lens) // 2
        self.lenses = len(self.lens) // 2
        # brings[i][j]: turn -> notch of plate i that then lies over disc j
        self.brings = []
        for i in range(layout.m):
            row = {}
            for j in layout.near[i]:
                row[j] = {layout.turn(i, k, j): k for k in layout.near[i]
                          if layout.dist[i][k] == layout.dist[i][j] and layout.r[k] == layout.r[j]}
            self.brings.append(row)
        self.useful = [sorted(set(layout.regular(i)) if only_regular else
                              {t for row in self.brings[i].values() for t in row}, key=degrees)
                       for i in range(layout.m)]
        one = layout.plane(1)
        self.start = ((one,) * layout.m,
                      tuple(tuple((self.lens[i, j], int(i > j)) for j in layout.near[i]) for i in range(layout.m)))

    def open(self, state, j):
        return all(state[0][i] in self.brings[i][j] for i in self.L.near[j])

    def turn_to(self, state, i, t):
        """Position after disc i turns until its total turn is t."""
        turns, held = state
        turns = turns[:i] + (t,) + turns[i + 1:]
        held = list(held)
        for j in self.L.near[i]:
            k = self.brings[i][j].get(t)
            slot = self.L.near[j].index(self.brings[j][i][turns[j]])
            item = held[i][self.L.near[i].index(k)] if k is not None else None
            row = list(held[j])
            row[slot] = (item[0], 1 - item[1]) if item else None
            held[j] = tuple(row)
        return turns, tuple(held)

    def explore(self, limit=200000):
        """All positions in which every disc stands at a useful stop, with the moves between them."""
        seen, order, edges = {self.start: 0}, [self.start], []
        for state in order:
            for i in range(self.L.m):
                if len(self.useful[i]) > 1 and self.open(state, i):
                    for t in self.useful[i]:
                        if t != state[0][i]:
                            new = self.turn_to(state, i, t)
                            if new not in seen:
                                seen[new] = len(order)
                                order.append(new)
                                assert len(order) <= limit, "too many positions"
                            edges.append((seen[state], seen[new], i, t))
        return order, edges

    def home(self, order):
        """Positions whose cuts look like the start."""
        keep = [set(self.L.regular(i)) | {self.L.plane(1)} for i in range(self.L.m)]
        return [s for s in order if all(t in keep[i] for i, t in enumerate(s[0]))]

    def arrangement(self, state):
        """Which lens lies over each overlap, and with which rim forward, at a home position."""
        out = []
        for (i, j), n in sorted(self.lens.items()):
            if i < j:
                out.append(state[1][i][self.L.near[i].index(self.brings[i][j][state[0][i]])])
        return tuple(out)


def report(layout):
    """Numbers quoted in the note."""
    machine = Machine(layout)
    order, edges = machine.explore()
    homes = {machine.arrangement(s) for s in machine.home(order)}
    plain, _ = Machine(layout, only_regular=True).explore()
    few = {machine.arrangement(s) for s in plain}
    return dict(discs=layout.m, lenses=machine.lenses, pieces=layout.m + machine.lenses,
                positions=len(order), moves=len(edges) // 2, arrangements=len(homes),
                places=len({tuple(a for a, _ in h) for h in homes}),
                regular_arrangements=len(few))


# ---------------------------------------------------------------- direct check by points on circles

def circle_points(layout, j, n):
    """n exact points on circle j, nearly evenly spread. Each is an exact rational turn of one point."""
    for a in range(n):
        t = F(tan(pi * (2 * a + 1 - n) / (2 * n))).limit_denominator(60)
        w = 1 + t * t
        yield layout.c[j] + layout.plane((1 - t * t) / w, 2 * t / w) * layout.r[j]


def is_cut(layout, moves, p):
    """Is p on a cut after the moves (disc, turn)? Traced back to the start, for any layout."""
    for i, t in reversed(moves):
        v = p - layout.c[i]
        s = (v.norm() - layout.r[i] * layout.r[i]).sign()
        if s == 0:
            return True
        if s < 0:
            p = layout.c[i] + v * t.conj()
    return any((p - c).norm() == r * r for c, r in zip(layout.c, layout.r))


def can_turn(layout, moves, j, n=60):
    """False is a proof that disc j is blocked. True means that n points of its circle are cut."""
    return all(is_cut(layout, moves, p) for p in circle_points(layout, j, n))


def centers_after(layout, moves):
    """Centers and radii of all circles that can carry a cut after the moves."""
    out = set(zip(layout.c, layout.r))
    for i, t in moves:
        out |= {(layout.c[i] + (p - layout.c[i]) * t, r) for p, r in out}
    return out


def later_stops(layout, moves, i, n=60):
    """Stops of disc i after the moves, with the overlapping discs that can turn there."""
    found = {}
    for p, r in centers_after(layout, moves):
        for j in layout.near[i]:
            if r == layout.r[j] and (p - layout.c[i]).norm() == layout.dist[i][j]:
                t = (layout.c[j] - layout.c[i]) / (p - layout.c[i])
                if t not in found:
                    found[t] = {k for k in layout.near[i] if can_turn(layout, moves + [(i, t)], k, n)}
    return {t: free for t, free in found.items() if free}


# ---------------------------------------------------------------- examples

GAUSS = Plane(4)        # rational coordinates
EIGHT = Plane(8)        # with the square root of 2
TWELVE = Plane(12)      # with the square root of 3


def equilateral(r=F(14, 25)):
    """Three equal discs, each two one unit apart."""
    w = TWELVE.root(6)
    return Layout(TWELVE, [(TWELVE(0), r), (TWELVE(1), r), (w, r)])


def bent_row():
    """Four equal discs in a bent row with irregular angles."""
    return Layout(GAUSS, [((-6, 8), 6), ((0, 0), 6), ((10, 0), 6), ((16, 8), 6)])


def straight_row():
    return Layout(GAUSS, [((-10, 0), 6), ((0, 0), 6), ((10, 0), 6), ((20, 0), 6)])


def rhombus():
    """Four equal discs at the corners of a rhombus made of four triangles with sides 3, 4, 5."""
    return Layout(GAUSS, [((3, 0), F(14, 5)), ((0, 4), F(14, 5)), ((-3, 0), F(14, 5)), ((0, -4), F(14, 5))])


def helicopter_rhombus():
    """The same with the angle of the Helicopter Cube, whose cosine is one third."""
    w = EIGHT.root(8)
    root2 = w + w.conj()
    # half diagonals 1 and the square root of 2, so the side is the square root of 3
    r = F(97, 100)
    return Layout(EIGHT, [(EIGHT(1), r), (EIGHT(0, 1) * root2, r), (EIGHT(-1), r), (EIGHT(0, -1) * root2, r)])


def flat_helicopter():
    """A disc with four neighbors at the corners of a 6 by 8 rectangle, and a partner of one corner."""
    r = F(14, 5)
    return Layout(GAUSS, [((0, 0), r), ((3, 4), r), ((-3, 4), r), ((-3, -4), r), ((3, -4), r), ((6, 8), r)])


EXAMPLES = [("three equal discs in an equilateral triangle", equilateral),
            ("straight row of four", straight_row),
            ("bent row of four", bent_row),
            ("rhombus of four", rhombus),
            ("rhombus with the Helicopter Cube angle", helicopter_rhombus),
            ("half turns with one irregular stop", flat_helicopter)]


def wheel(n):
    """A finite clean layout with overlapping discs of regular orders n and 2."""
    plane = Plane(4 * n // gcd(4, n) if n % 4 else n)
    corner = [plane.root(n, k) if n > 1 else plane(1) for k in range(n)]
    small = (plane(1) - (corner[1] + corner[1].conj()) / 2) / 2      # sin(180 deg / n) squared
    big = plane(1) - small / 2
    return Layout(plane, [(plane(0), big)] + [(p, small) for p in corner] + [(corner[0] * 2, big)])


# ---------------------------------------------------------------- searches

def check_wheels(top=12):
    for n in range(3, top + 1):
        L = wheel(n)
        assert L.clean() and L.loose() and L.order(0) == n and L.order(1) == 2
        assert all(L.order(i) == 1 for i in range(2, L.m))
    seven = Plane(20)
    L = Layout(seven, [(seven(0), F(14, 25))] + [(seven.root(5, k), F(14, 25)) for k in range(5)]
               + [(seven(2), F(14, 25))])
    assert L.clean() and L.order(0) == 5 and L.order(1) == 2
    return "clean wheels with %d to %d neighbors, and seven equal discs with order 5" % (3, top)


def check_three(size=4, radii=(F(6, 5), F(17, 10), F(5, 2)), n=40):
    """Theorem 9 against direct tests of points, for all triangles on a small grid."""
    spots = [(x, y) for x in range(size) for y in range(size)]
    tried = stops = 0
    for a, b in itertools.combinations(spots[1:], 2):
        for rs in itertools.product(radii, repeat=3):
            try:
                L = Layout(GAUSS, list(zip([(0, 0), a, b], rs)))
            except AssertionError:
                continue
            if not L.connected():
                continue
            tried += 1
            for i in range(3):
                told = {t: free for t, free in L.stops(i).items()}
                assert later_stops(L, [], i, n) == told
                for t, free in told.items():
                    if t == GAUSS(1) or len(free) == len(L.near[i]):
                        continue
                    stops += 1
                    (k,) = free
                    for after in later_stops(L, [(i, t)], k, n):
                        assert after == GAUSS(1), "a second disc has a stop"
    return "%d layouts of three discs, %d stops that block a disc, no further stop after any" % (tried, stops)


def check_triangle(n=72):
    """Equal discs in an equilateral triangle: a second stop exists up to the distance over root 3."""
    out = []
    w = TWELVE.root(6)
    for r in (F(51, 100), F(57, 100), F(3, 5), F(7, 10), F(1), F(13, 10), F(3, 2), F(3)):
        L = equilateral(r)
        more = [t for t in later_stops(L, [(0, w)], 2, n) if t != TWELVE(1)]
        assert bool(more) == L.loose() == (r * r * 3 <= 1)
        out.append("%s:%d" % (r, len(more)))
    return "second stops by radius " + " ".join(out)


def check_clean():
    """Theorems 5 and 6 and Corollary 7 on all sets of points in small patches."""
    w = TWELVE.root(6)
    patches = [(GAUSS, [GAUSS(x, y) for x in range(4) for y in range(3)], (F(11, 20), F(3, 4), F(21, 20), F(11, 10))),
               (TWELVE, [TWELVE(0)] + [w_ for k in range(6) for w_ in [TWELVE.root(6, k)]]
                + [TWELVE(2), w * 2, w + 1], (F(11, 20), F(9, 10), F(11, 10)))]
    sets = clean = 0
    for plane, spots, radii in patches:
        for r in radii:
            whole = Layout(plane, [(p, r) for p in spots])
            for size in range(2, len(spots) + 1):
                for pick in itertools.combinations(range(len(spots)), size):
                    groups = []
                    inside = set(pick)
                    ok = True
                    for i in pick:
                        rings = [[j for j in ring if j in inside] for ring in whole.rings(i)]
                        rings = [ring for ring in rings if ring]
                        sizes = {len(ring) for ring in rings}
                        if len(sizes) > 1 or any(
                                sum((whole.c[j] for j in ring), plane(0)) != whole.c[i] * len(ring)
                                for ring in rings if len(ring) > 1) or any(
                                not _regular(whole, i, ring) for ring in rings if len(ring) > 2):
                            ok = False
                            break
                        groups.append((i, rings))
                    sets += 1
                    if not ok:
                        continue
                    clean += 1
                    ends = 0
                    for i, rings in groups:
                        ends += not rings or len(rings[0]) == 1
                        for ring in rings:
                            assert len(ring) <= 5
                            if len(ring) >= 3:
                                assert all(k not in whole.near[j] for j in ring for k in ring)
                    assert ends >= 2
    return "%d sets of equal discs, %d clean, all without crowded groups and with idle corners" % (sets, clean)


def _regular(L, i, ring):
    turns = {L.turn(i, ring[0], j) for j in ring}
    return all(a * b in turns for a in turns for b in turns)


def check_loose(rounds=400, seed=5):
    """Theorem 10 on random loose layouts: rearrangement exactly when a mobile pair exists."""
    import random
    rng = random.Random(seed)
    w = TWELVE.root(6)
    grids = [(GAUSS, [GAUSS(x, y) for x in range(-4, 5) for y in range(-4, 5)], (F(11, 5), F(13, 5), F(3, 2), F(7, 4))),
             (TWELVE, [TWELVE(x) + w * y for x in range(-2, 3) for y in range(-2, 3)], (F(11, 20), F(57, 100), F(1, 3), F(3, 4)))]
    seen = [0, 0]
    biggest = 0
    while sum(seen) < rounds:
        plane, spots, radii = rng.choice(grids)
        pair = rng.choices(radii, k=2)
        discs = [(p, rng.choice(pair)) for p in rng.sample(spots, rng.choice((3, 4, 4, 5)))]
        try:
            L = Layout(plane, discs)
        except AssertionError:
            continue
        if not L.connected() or not L.loose() or any(L.order(i) > 1 for i in range(L.m)):
            continue
        machine = Machine(L)
        order, _ = machine.explore()
        biggest = max(biggest, len(order))
        moved = len({machine.arrangement(s) for s in machine.home(order)}) > 1
        assert moved == bool(L.mobile())
        seen[moved] += 1
    return "%d loose layouts that never rearrange and %d that do, up to %d positions" % (seen[0], seen[1], biggest)


def check_direct(rounds=12, length=6, seed=3, n=72):
    """The notch rule of Theorem 10 against direct tests of points along random plays."""
    import random
    rng = random.Random(seed)
    tests = 0
    for make in (equilateral, bent_row, rhombus, flat_helicopter):
        L = make()
        machine = Machine(L)
        for _ in range(rounds):
            state, moves = machine.start, []
            for _ in range(length):
                free = [i for i in range(L.m) if machine.open(state, i)]
                i = rng.choice(free)
                t = rng.choice(machine.useful[i])
                moves.append((i, t * state[0][i].conj()))
                state = machine.turn_to(state, i, t)
            for j in range(L.m):
                assert can_turn(L, moves, j, n) == machine.open(state, j)
                tests += 1
    return "%d tests of a disc after a random play agree" % tests


def check_units():
    """Theorem 8: short whole combinations of roots of unity with length 1 are roots of unity."""
    found = 0
    for n in (8, 12, 20):
        plane = Plane(n)
        reach = 2 if plane.deg == 4 else 1
        roots = set(P(plane, c) for c in plane.powers)
        for c in itertools.product(range(-reach, reach + 1), repeat=plane.deg):
            p = P(plane, c)
            if p.norm() == plane(1):
                assert p in roots
                found += 1
    return "%d combinations of length 1, all roots of unity" % found


def main():
    if "--check" in sys.argv[1:]:
        for check in (check_wheels, check_units, check_triangle, check_three, check_clean, check_loose, check_direct):
            print("%s: %s" % (check.__name__, check()), flush=True)
        return
    for name, make in EXAMPLES:
        L = make()
        print(name)
        for i in range(L.m):
            s = ", ".join("%.2f opens %s" % (degrees(t), sorted(free))
                          for t, free in sorted(L.stops(i).items(), key=lambda x: degrees(x[0])))
            print("  disc %d, regular order %d: %s" % (i, L.order(i), s))
        print("  ", report(L))


if __name__ == "__main__":
    main()
