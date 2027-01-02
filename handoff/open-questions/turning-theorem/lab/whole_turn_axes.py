#!/usr/bin/env python3
"""For which twisty puzzles does stopping a turn partway never open another turn?

See research/universal/whole_turn_axes.md. Python 3.9+, standard library. Every decision is exact: the
coordinates are numbers p + q*sqrt(d) with fractions p and q. Floats only print angles.

MODEL. A cut is a pair (axis, h): the circle of points x of the unit sphere with x.axis = h*|axis|, with
0 <= h < 1. Its cap is the side with x.axis > h*|axis|. A cut with h = 0 is the same circle for the axis
and its opposite, so it is entered once for each end of its axis.

CLOSED. Around cap i take the cuts that cross it. Two are of one kind when they have the same h and the
same distance from axis i. The system is closed when every turn about axis i that carries a crossing cut
to a crossing cut carries all crossing cuts to crossing cuts.

    python -B lab/whole_turn_axes.py            the list for prisms, tetrahedron, cube, dodecahedron
    python -B lab/whole_turn_axes.py examples   rows of caps, networks, nested caps, three caps
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import acos, atan2, cos, degrees, pi, sqrt
import sys


# ------------------------------------------------------------------ numbers p + q*sqrt(d)

class N:
    __slots__ = ("p", "q", "d")

    def __init__(self, p, q=0, d=1):
        self.p, self.q, self.d = F(p), F(q), (d if q else 1)

    def _d(self, o):
        assert self.d == 1 or o.d == 1 or self.d == o.d, "two different roots"
        return max(self.d, o.d)

    def __add__(self, o):
        o = num(o)
        return N(self.p + o.p, self.q + o.q, self._d(o))

    def __neg__(self):
        return N(-self.p, -self.q, self.d)

    def __sub__(self, o):
        return self + (-num(o))

    def __mul__(self, o):
        o = num(o)
        d = self._d(o)
        return N(self.p * o.p + d * self.q * o.q, self.p * o.q + self.q * o.p, d)

    __radd__, __rmul__ = __add__, __mul__

    def __truediv__(self, o):
        o = num(o)
        n = o.p * o.p - o.d * o.q * o.q
        return self * N(o.p / n, -o.q / n, o.d)

    def sign(self):
        p, q = self.p, self.q
        if p >= 0 and q >= 0:
            return int(p > 0 or q > 0)
        if p <= 0 and q <= 0:
            return -1
        big = p * p - self.d * q * q
        return (1 if p > 0 else -1) * (1 if big > 0 else -1)

    def __eq__(self, o):
        o = num(o)
        return self.p == o.p and self.q == o.q and (self.q == 0 or self.d == o.d)

    def __hash__(self):
        return hash((self.p, self.q))

    def __float__(self):
        return float(self.p) + float(self.q) * sqrt(self.d)

    def __repr__(self):
        return str(self.p) if not self.q else f"{self.p}{'+' if self.q > 0 else ''}{self.q}r{self.d}"


def num(x):
    return x if isinstance(x, N) else N(x)


def sign_root(a, b, m):
    """The sign of a + b*sqrt(m) for numbers a, b and m > 0."""
    s, t = a.sign(), b.sign()
    if s == 0 or t == 0 or s == t:
        return s if s else t
    c = (a * a - b * b * m).sign()
    return s * c if c else 0


def vec(*v):
    return tuple(num(x) for x in v)


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def neg(a):
    return tuple(-x for x in a)


# ------------------------------------------------------------------ what one axis sees

def distance(a, b):
    """A name for the angle between two axes: the sign of its cosine and the square of the cosine."""
    g = dot(a, b)
    return g.sign(), g * g / (dot(a, a) * dot(b, b))


def angle(a, b):
    s, c = distance(a, b)
    return degrees(acos(max(-1.0, min(1.0, s * sqrt(float(c))))))


def seen(a, u, v):
    """A name for the turn about axis a from u to v, as seen along a. None if u or v is on the line of a.

    The turn has cosine c*re and sine c*|a|*im for a positive c, so the two signs and the ratio name it."""
    aa = dot(a, a)
    re = aa * dot(u, v) - dot(a, u) * dot(a, v)
    im = dot(a, cross(u, v))
    if re.sign() == 0:
        return (0, im.sign(), N(0))
    return (re.sign(), im.sign(), im / re)


def turn_degrees(a, name):
    s, t, q = name
    if s == 0:
        return 90.0 * t
    return degrees(atan2(s * float(q) * sqrt(float(dot(a, a))), s))


def parallel(a, b):
    return all(x == 0 for x in cross(a, b))


def crosses(a, h, b, k):
    """Do the circles of the cuts (a,h) and (b,k) meet in two points? a and b are on different lines."""
    g, m = dot(a, b), dot(a, a) * dot(b, b)
    h, k = F(h), F(k)
    left = N(1 - h * h - k * k) - g * g / m
    return sign_root(left, N(2 * h * k) * g / m, m) > 0


def beyond(a, h, b):
    """Is the axis b inside the cap (a,h)?"""
    g, m = dot(a, b), dot(a, a) * dot(b, b)
    return sign_root(N(-F(h)), g / m, m) > 0


def nested(a, h, b, k):
    """Caps about different lines that do not cross and still share points."""
    return not crosses(a, h, b, k) and (beyond(a, h, b) or beyond(b, k, a))


def ends(cuts):
    """Enter a cut through the center once for each end of its axis."""
    out = []
    for a, h in cuts:
        for c in [(a, F(h))] + ([(neg(a), F(0))] if h == 0 else []):
            if c not in out:
                out.append(c)
    return out


class View:
    """Cap i of a system together with the cuts that cross it."""

    def __init__(self, cuts, i, whole=False):
        self.a, self.h = cuts[i]
        self.near = [c for c in cuts if not parallel(c[0], self.a)
                     and (whole or crosses(self.a, self.h, *c))]
        self.kinds = {}
        for n, (b, k) in enumerate(self.near):
            self.kinds.setdefault((distance(self.a, b), k), []).append(n)

    def maps(self, name):
        """Does the turn called `name` carry the cuts in view to cuts in view?"""
        return all(any(seen(self.a, self.near[u][0], self.near[v][0]) == name for v in kind)
                   for kind in self.kinds.values() for u in kind)

    def stops(self):
        """Every turn that carries a crossing cut to a crossing cut."""
        return {seen(self.a, self.near[u][0], self.near[v][0])
                for kind in self.kinds.values() for u in kind for v in kind}

    def closed(self):
        return all(self.maps(t) for t in self.stops())

    def order(self):
        """How many of the stops are whole turns. This counts the turn by nothing."""
        return sum(self.maps(t) for t in self.stops())

    def even(self):
        """The test with a protractor: every kind is equally spaced and all kinds have one size."""
        sizes = {len(k) for k in self.kinds.values()}
        if len(sizes) > 1:
            return False
        for kind in self.kinds.values():
            steps = {frozenset([seen(self.a, self.near[u][0], self.near[v][0]) for v in kind])
                     for u in kind}
            if len(steps) > 1:
                return False
        return len({frozenset(seen(self.a, self.near[k[0]][0], self.near[v][0]) for v in k)
                    for k in self.kinds.values()}) <= 1


def closed(cuts):
    cuts = ends(cuts)
    return all(View(cuts, i).closed() for i in range(len(cuts)))


def orders(cuts):
    cuts = ends(cuts)
    return [View(cuts, i).order() for i in range(len(cuts))]


def no_nesting(cuts):
    cuts = ends(cuts)
    return not any(nested(*x, *y) for x, y in combinations(cuts, 2) if not parallel(x[0], y[0]))


def connected(cuts):
    """Is every cut joined to every other by a chain of cuts that cross or share a line?"""
    cuts = ends(cuts)
    done, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for j in range(len(cuts)):
            if j not in done and (parallel(cuts[i][0], cuts[j][0]) or crosses(*cuts[i], *cuts[j])):
                done.add(j)
                todo.append(j)
    return len(done) == len(cuts)


def symmetric(cuts):
    """Does every whole turn of every cap carry the set of all cuts to itself?"""
    cuts = ends(cuts)
    for i in range(len(cuts)):
        v, w = View(cuts, i), View(cuts, i, whole=True)
        if not all(w.maps(t) for t in v.stops() if v.maps(t)):
            return False
    return True


# ------------------------------------------------------------------ the axes of the regular solids

def even_perms(v):
    return [v, (v[1], v[2], v[0]), (v[2], v[0], v[1])]


def signs(v):
    return {tuple(s * x for s, x in zip(e, v)) for e in product((1, -1), repeat=3)}


def unique(vs):
    out = []
    for v in vs:
        v = vec(*v)
        if v not in out:
            out.append(v)
    return out


PHI, PSI = N(F(1, 2), F(1, 2), 5), N(F(-1, 2), F(1, 2), 5)      # golden ratio and one over it


def solids():
    """For each symmetry: the orbits of axes that some turn fixes, as name -> (order of the turn, axes)."""
    f = unique(s for v in even_perms((1, 0, 0)) for s in signs(v))
    c = unique(signs((1, 1, 1)))
    e = unique(s for v in even_perms((1, 1, 0)) for s in signs(v))
    t = unique([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)])
    five = unique(s for v in even_perms((num(0), num(1), PHI)) for s in signs(v))
    three = unique(list(signs((num(1), num(1), num(1))))
                   + [s for v in even_perms((num(0), PHI, PSI)) for s in signs(v)])
    two = unique([s for v in even_perms((num(2), num(0), num(0))) for s in signs(v)]
                 + [s for v in even_perms((num(1), PSI, PHI)) for s in signs(v)])
    assert [len(x) for x in (f, c, e, t, five, three, two)] == [6, 8, 12, 4, 12, 20, 30]
    return {
        "tetrahedron": {"corner": (3, t), "face": (3, [neg(v) for v in t]), "edge": (2, f)},
        "cube": {"face": (4, f), "corner": (3, c), "edge": (2, e)},
        "dodecahedron": {"face": (5, five), "corner": (3, three), "edge": (2, two)},
    }


def prism(m):
    """The symmetry of a prism with m sides, m = 2, 3, 4 or 6: the two ends and two rings of m axes.

    The 2m side axes are equally spaced on a great circle and belong to the rings in turn."""
    r2, r3 = N(0, F(1, 2), 2), N(0, F(1, 2), 3)
    corner = {2: [(1, 0)], 4: [(1, 0), (r2, r2)], 6: [(1, 0), (r3, F(1, 2)), (F(1, 2), r3)]}
    if m == 3:
        side = [(1, 0), (F(1, 2), r3), (F(-1, 2), r3), (-1, 0), (F(-1, 2), -r3), (F(1, 2), -r3)]
    else:
        side = [t for k in range(4) for x, y in corner[m]
                for t in [[(x, y), (-num(y), x), (-num(x), -num(y)), (y, -num(x))][k]]]
    side = [vec(x, y, 0) for x, y in side]
    return {"end": (m, [vec(0, 0, 1), vec(0, 0, -1)]), "side": (2, side[::2]), "other side": (2, side[1::2])}


def prism_rule(m, view):
    """Closed unless an end cut and a side cut at right angles have one depth and cross, and some other
    side cut crosses too. `view` lists (name, steps from the cap, depth) of the cuts that cross a side
    cap, where steps counts the 2m side axes and an end has steps None."""
    ends_ = {h for n, k, h in view if k is None}
    right = any(h in ends_ for n, k, h in view if k is not None and 2 * k == m)
    return not (right and any(k is not None and 2 * k != m for n, k, h in view))


def shells(a, orbit):
    """The axes of an orbit off the line of a, sorted by distance from a."""
    out = {}
    for b in orbit:
        if not parallel(a, b):
            out.setdefault(distance(a, b), []).append(b)
    return sorted(out.values(), key=lambda s: angle(a, s[0]))


def even_shell(a, order, shell):
    """Is the shell one turn of `order` equally spaced axes?"""
    if len(shell) != order:
        return False
    sets = {frozenset(seen(a, u, v) for v in shell) for u in shell}
    return len(sets) == 1


def table(orbits):
    """For every two orbits P, Q the sizes of the shells of Q around P and the first uneven shell."""
    out = {}
    for p, (m, ps) in orbits.items():
        for q, (_, qs) in orbits.items():
            row = shells(ps[0], qs)
            bad = [s for s in row if not even_shell(ps[0], m, s)]
            out[p, q] = ([(round(angle(ps[0], s[0]), 2), len(s), even_shell(ps[0], m, s)) for s in row],
                         round(angle(ps[0], bad[0][0]), 2) if bad else None)
    return out


class Orbits:
    """Fast exact test of unions of whole orbits with one depth each."""

    def __init__(self, orbits):
        self.names = list(orbits)
        self.order = [orbits[n][0] for n in self.names]
        self.ax = [(k, v) for k, n in enumerate(self.names) for v in orbits[n][1]]
        self.rep = [next(i for i, (k, _) in enumerate(self.ax) if k == r) for r in range(len(self.names))]
        self.dist, self.turn, self.group = [], [], []
        for r in self.rep:
            a = self.ax[r][1]
            ok = [i for i, (_, v) in enumerate(self.ax) if not parallel(a, v)]
            self.group.append(ok)
            self.dist.append({i: distance(a, self.ax[i][1]) for i in ok})
            self.turn.append({(i, j): seen(a, self.ax[i][1], self.ax[j][1]) for i in ok for j in ok})
        self.cache = {}

    def crossing(self, r, i, h, k):
        key = (r, self.ax[i][0], self.dist[r][i], h, k)
        if key not in self.cache:
            self.cache[key] = crosses(self.ax[self.rep[r]][1], h, self.ax[i][1], k)
        return self.cache[key]

    def nest(self, hs):
        for r, h in enumerate(hs):
            for i in self.group[r] if h is not None else ():
                k = hs[self.ax[i][0]]
                if k is None or self.crossing(r, i, h, k):
                    continue
                key = ("n", r, self.ax[i][0], self.dist[r][i], h, k)
                if key not in self.cache:
                    self.cache[key] = nested(self.ax[self.rep[r]][1], h, self.ax[i][1], k)
                if self.cache[key]:
                    return True
        return False

    def near(self, r, hs):
        h = hs[r]
        return [i for i in self.group[r] if hs[self.ax[i][0]] is not None
                and self.crossing(r, i, h, hs[self.ax[i][0]])]

    def closed(self, hs):
        """The definition, tried on one cap of every orbit. hs gives each orbit a depth or None.
        An orbit with depth 0 must hold both ends of its axes."""
        for r, h in enumerate(hs):
            if h is None:
                continue
            kinds = {}
            for i in self.near(r, hs):
                kinds.setdefault((self.dist[r][i], hs[self.ax[i][0]]), []).append(i)
            stops = {self.turn[r][i, j] for k in kinds.values() for i in k for j in k}
            for t in stops:
                for k in kinds.values():
                    if not all(any(self.turn[r][i, j] == t for j in k) for i in k):
                        return False
        return True

    def predicted(self, hs):
        """The rule of the note: every crossing shell is even, and no two orbits of one depth have
        crossing axes at the same distance."""
        for r, h in enumerate(hs):
            if h is None:
                continue
            groups = {}
            for i in self.near(r, hs):
                groups.setdefault((self.dist[r][i], self.ax[i][0]), []).append(self.ax[i][1])
            if not all(even_shell(self.ax[self.rep[r]][1], self.order[r], s) for s in groups.values()):
                return False
            at = [(d, hs[k]) for d, k in groups]
            if len(set(at)) < len(at):
                return False
        return True


GRID = sorted({F(round(1000 * cos(k * pi / 36)), 1000) for k in range(1, 19)})


def sweep(orbits, heights, larger=lambda hs: False):
    """Compare the definition with the rule for all depths on a grid.

    Returns counts and the systems where they differ. Left out are systems that `larger` names, because
    they have more symmetry than the table assumes, and a system that falls apart into parts which
    never meet, if the rule fails for it: a part alone can have more symmetry too."""
    o = Orbits(orbits)
    both = {n: all(neg(v) in orbits[n][1] for v in orbits[n][1]) for n in orbits}
    counts, odd = {"closed": 0, "not closed": 0, "nested": 0, "larger": 0, "separate": 0}, []
    for hs in product([None] + heights, repeat=len(orbits)):
        if all(h is None for h in hs) or any(h == 0 and not both[n] for h, n in zip(hs, o.names)):
            continue
        if larger(dict(zip(o.names, hs))):
            counts["larger"] += 1
            continue
        if o.nest(hs):
            counts["nested"] += 1
            continue
        c, p = o.closed(hs), o.predicted(hs)
        if c != p and not connected([(v, hs[k]) for k, v in o.ax if hs[k] is not None]):
            counts["separate"] += 1
            continue
        counts["closed" if c else "not closed"] += 1
        if c != p:
            odd.append((dict(zip(o.names, hs)), c, p))
    return counts, odd


def sweep_prism(m, heights):
    """The same for prisms with the rule `prism_rule`. Returns (closed, not closed, differences)."""
    orbits = prism(m)
    o = Orbits(orbits)
    where = {}                                      # steps from the first side axis of each ring
    side = [None] * (2 * m)
    side[::2], side[1::2] = orbits["side"][1], orbits["other side"][1]
    for r, start in ((1, 0), (2, 1)):
        for i, (k, v) in enumerate(o.ax):
            if k:
                d = (side.index(v) - start) % (2 * m)
                where[r, i] = min(d, 2 * m - d)
            else:
                where[r, i] = None
    counts, odd = [0, 0], []
    for hs in product([None] + heights, repeat=3):
        if all(h is None for h in hs) or o.nest(hs) or (m == 3 and 0 in hs[1:]):
            continue
        c = o.closed(hs)
        p = all(prism_rule(m, [(o.ax[i][0], where[r, i], hs[o.ax[i][0]]) for i in o.near(r, hs)])
                for r in (1, 2) if hs[r] is not None)
        counts[0 if c else 1] += 1
        if c != p:
            odd.append(hs)
    return counts[0], counts[1], odd


# ------------------------------------------------------------------ single examples

def row(n, x=F(3, 5), y=F(4, 5)):
    """n axes on a great circle, each one step of cosine x and sine y after the last."""
    c, s, out = F(1), F(0), []
    for _ in range(n):
        out.append(vec(c, s, 0))
        c, s = c * x - s * y, c * y + s * x
    return out


def network():
    """Thirty axes: the six face axes of a cube and two more at 30 degree steps between neighbors."""
    r3 = N(0, F(1, 2), 3)
    out = [v for v in solids()["cube"]["face"][1]]
    for i, j in combinations(range(3), 2):
        for s, t in product((1, -1), repeat=2):
            for x, y in ((r3, num(F(1, 2))), (num(F(1, 2)), r3)):
                v = [num(0)] * 3
                v[i], v[j] = s * x, t * y
                out.append(tuple(v))
    return out


def three_caps():
    """Cube blocks for equal cuts at right angles about +x, +y, +z. Quarter turns are all stops there.

    The 26 cubies of a cube are glued into the pieces of the three cuts. Returns the number of
    positions with the turns they leave open, and the positions with all cuts in place."""
    cubies = [c for c in product((-1, 0, 1), repeat=3) if c != (0, 0, 0)]
    piece = {c: tuple(x == 1 for x in c) for c in cubies}
    one = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

    def quarter(ax, v):
        a, b = (ax + 1) % 3, (ax + 2) % 3
        w = list(v)
        w[a], w[b] = -v[b], v[a]
        return tuple(w)

    def place(m, c):
        return tuple(sum(m[i][k] * c[i] for i in range(3)) for k in range(3))

    start = tuple(one for _ in cubies)

    def open_turn(s, ax):
        side = {}
        for m, c in zip(s, cubies):
            side.setdefault(piece[c], set()).add(place(m, c)[ax] == 1)
        return all(len(v) == 1 for v in side.values())

    def turn(s, ax):
        return tuple(tuple(quarter(ax, v) for v in m) if place(m, c)[ax] == 1 else m
                     for m, c in zip(s, cubies))

    seen_, todo = {start}, [start]
    while todo:
        s = todo.pop()
        for ax in range(3):
            if open_turn(s, ax):
                t = turn(s, ax)
                if t not in seen_:
                    seen_.add(t)
                    todo.append(t)

    def home(s):
        pattern = {}
        for m, c in zip(s, cubies):
            pattern.setdefault(piece[c], set()).add(place(m, c))
        return {frozenset(v) for v in pattern.values()} == home0

    home0 = {frozenset(c for c in cubies if piece[c] == p) for p in set(piece.values())}
    opens = {s: [ax for ax in range(3) if open_turn(s, ax)] for s in seen_}
    return opens, [s for s in seen_ if home(s)], start


def double_stop():
    """Nested caps where two stops together open a cut that no single stop opens.

    Returns (cuts, all single stops are whole, the two turns carry the small cap onto the other)."""
    def turn(axis, c, s, v):                        # turn about a unit axis by cosine c and sine s
        d, w = dot(axis, v), cross(axis, v)
        return tuple(c * v[k] + s * w[k] + (1 - c) * d * axis[k] for k in range(3))
    z = vec(0, 0, 1)
    mid = vec(F(3, 5), 0, F(4, 5))
    low = vec(F(7, 25), 0, F(24, 25))               # inside the middle cap, off its axis
    c, s = F(-3, 5), F(4, 5)
    moved = turn(mid, F(0), F(1), low)              # the middle cap stops at a right angle
    target = turn(z, c, s, moved)                   # then the large cap stops at 127 degrees
    return [(z, F(1, 10)), (mid, F(17, 20)), (low, F(99, 100)), (target, F(99, 100))], moved


def inside(a, h, b, k):
    """Does the cap (b,k) lie in the cap (a,h)?"""
    return nested(a, h, b, k) and beyond(a, h, b) and k >= h


def loose_view(cuts, i):
    """Like View, but with every cut that enters cap i, crossing or inside."""
    a, h = cuts[i]
    near = [c for c in cuts if not parallel(c[0], a) and (crosses(a, h, *c) or inside(a, h, *c))]
    v = View(cuts, i)
    v.near, v.kinds = near, {}
    for n, (b, k) in enumerate(near):
        v.kinds.setdefault((distance(a, b), k), []).append(n)
    return v


# ------------------------------------------------------------------ a play with real points

def spin(w, a):
    """The rotation with quaternion (w, a) for whole numbers, as rows of fractions."""
    x, y, z = a
    n = w * w + x * x + y * y + z * z
    return [[F(w*w + x*x - y*y - z*z, n), F(2*(x*y - w*z), n), F(2*(x*z + w*y), n)],
            [F(2*(x*y + w*z), n), F(w*w - x*x + y*y - z*z, n), F(2*(y*z - w*x), n)],
            [F(2*(x*z - w*y), n), F(2*(y*z + w*x), n), F(w*w - x*x - y*y + z*z, n)]]


def play(axes, height, turns, steps, seed, count=300, radius=10):
    """Turn a ball of random points by random turns, partial ones included, as long as no piece is cut.

    The points lie close to the cuts on both sides, so that a cut which is off by a few degrees is
    noticed. Cap i is the set of points x of the ball with x.axis > height. A piece is the set of points on the
    same side of every cut. A turn about axis i is given by its first quaternion entry w, and the
    others are the axis. At every step this looks for two open turns whose caps share points while the
    cuts in one of them are not where they started. Returns the first such step or None, and the number
    of moments at which two meeting turns were open after a partial turn had been made."""
    import random
    rnd = random.Random(seed)
    ip = lambda a, p: sum(x * y for x, y in zip(a, p))
    pts = []
    while len(pts) < count:
        a = axes[len(pts) // 2 % len(axes)]
        p = tuple(F(rnd.randint(-radius * 50, radius * 50), 50) for _ in range(3))
        t = (height - ip(a, p)) / F(ip(a, a))
        two = [tuple(x + (t + e) * y for x, y in zip(p, a)) for e in (F(1, 100), F(-1, 100))]
        if all(ip(q, q) < radius * radius for q in two):
            pts += two
    label = lambda p: tuple(ip(a, p) > height for a in axes)
    piece = [label(p) for p in pts]
    meet = {(i, j) for i in range(len(axes)) for j in range(len(axes))
            if i != j and any(l[i] and l[j] for l in piece)}
    partial = moments = 0
    last = None
    for step in range(steps):
        now = [label(p) for p in pts]
        sides = {}
        for a, b in zip(piece, now):
            sides.setdefault(a, []).append(b)
        opens = [i for i in range(len(axes)) if all(len({b[i] for b in v}) == 1 for v in sides.values())]
        for i in opens:
            if any((i, j) in meet for j in opens):
                moments += partial > 0
                old, new = {}, {}
                for a, b in zip(piece, now):
                    if b[i]:
                        old.setdefault(a, set()).add(b)
                        new.setdefault(b, set()).add(a)
                if any(len(v) > 1 for v in old.values()) or any(len(v) > 1 for v in new.values()):
                    return step, moments
        i, w = rnd.choice(opens), rnd.choice(turns)
        if last and last[0] in opens and rnd.random() < 0.4:
            i, w = last[0], -last[1]                 # take the last turn back
            last = None
        else:
            last = i, w
        partial += w not in turns[:2]
        m = spin(w, axes[i])
        pts = [tuple(ip(r, p) for r in m) if b[i] else p for p, b in zip(pts, now)]
    return None, moments


# ------------------------------------------------------------------ printing

def same_corners(hs):
    """Corner and face cuts of a tetrahedron with one depth, or both absent: this is a cube."""
    return hs["corner"] == hs["face"]


def show():
    for name, orbits in solids().items():
        print(f"\n{name}: distance x number of axes, ! marks an uneven shell")
        for (p, q), (shell, bad) in table(orbits).items():
            text = "  ".join(f"{d:g}x{n}{'' if ok else '!'}" for d, n, ok in shell)
            print(f"  {q:>6} axes around {p:<6} {text}   first uneven {bad}")
        counts, odd = sweep(orbits, GRID, same_corners if name == "tetrahedron" else lambda hs: False)
        print(f"  depths of 5, 10, ..., 90 degrees: {counts}, rule and definition differ {len(odd)} times")
    for m in (2, 3, 4, 6):
        a, b, odd = sweep_prism(m, GRID)
        print(f"prism with {m} sides: closed {a}, not closed {b}, rule and definition differ {len(odd)} times")


def examples():
    face = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    corner = [c for c in product((1, -1), repeat=3)]
    edge = [v for v in product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 2]
    print("play on face cuts  ", [play(face, 3, [1, -1, 2, -2, 3, -3], 60, k) for k in range(6)])
    print("play on corner cuts", [play(corner, 3, [1, -1, 2, -2, 5, -5], 60, k) for k in range(6)])
    print("play on edge cuts  ", [play(edge, 8, [0, 0, 2, -2], 60, k) for k in range(6)])
    for n in (3, 4, 5):
        cuts = [(v, F(17, 20)) for v in row(n)]
        print("row of", n, "closed", closed(cuts), "orders", orders(cuts), "symmetric", symmetric(cuts))
    cuts = [(v, F(19, 20)) for v in network()]
    print("network", len(cuts), "closed", closed(cuts), "orders", set(orders(cuts)),
          "no nesting", no_nesting(cuts), "connected", connected(cuts), "symmetric", symmetric(cuts))
    opens, home, start = three_caps()
    print("three caps: positions", len(opens), "home", len(home), "open from the start", opens[start])
    cuts, _ = double_stop()
    print("double stop:", [(loose_view(cuts, i).closed(), loose_view(cuts, i).order())
                           for i in range(4)])


if __name__ == "__main__":
    examples() if sys.argv[1:] == ["examples"] else show()
