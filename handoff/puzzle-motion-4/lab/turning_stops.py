"""Cuts and stops of a ball whose caps turn.

A grip is a cap: the points x of the unit sphere with x.a >= h.  Its turn
rotates the cap about its axis a.  Three tools:

  flood_stops     exact.  Axes z and x, orders 2, 3, 4, 6, squared depths
                  rational.  Counts the arrangements of the pieces.
  closure         floating point with a reported safety gap.  Carries the cuts
                  around until nothing new appears and counts the pieces.
  coincidences    exact.  The angles at which a turning cap shows a
                  neighbour a complete cut.

Run  python3 -B turning_stops.py  for the tables of the note.
"""
from fractions import Fraction as F
from math import acos, atan2, cos, gcd, pi, sin, sqrt, tan


# ---------------------------------------------------------------- exact part
class Q3:
    """p + q*sqrt(3) with rational p, q."""
    __slots__ = ("p", "q")

    def __init__(self, p, q=0):
        self.p, self.q = F(p), F(q)

    def __add__(self, o):
        return Q3(self.p + o.p, self.q + o.q)

    def __sub__(self, o):
        return Q3(self.p - o.p, self.q - o.q)

    def __mul__(self, o):
        return Q3(self.p * o.p + 3 * self.q * o.q, self.p * o.q + self.q * o.p)

    def sign(self):
        p, q = self.p, self.q
        if q == 0:
            return (p > 0) - (p < 0)
        if p == 0:
            return 1 if q > 0 else -1
        if (p > 0) == (q > 0):
            return 1 if p > 0 else -1
        big = p * p - 3 * q * q
        return (1 if big > 0 else -1) * (1 if p > 0 else -1)

    def key(self):
        return (self.p, self.q)


COS_SIN = {2: (Q3(-1), Q3(0)), 3: (Q3(F(-1, 2)), Q3(0, F(1, 2))),
           4: (Q3(0), Q3(1)), 6: (Q3(F(1, 2)), Q3(0, F(1, 2)))}


def exact_turn(axis, n):
    """Turn by 1/n about axis z (0) or x (1)."""
    c, s = COS_SIN[n]
    o, i, m = Q3(0), Q3(1), Q3(0) - s
    if axis == 0:
        return ((c, m, o), (s, c, o), (o, o, i))
    return ((i, o, o), (o, c, m), (o, s, c))


def mat_mul(a, b):
    return tuple(tuple(a[i][0] * b[0][j] + a[i][1] * b[1][j] + a[i][2] * b[2][j]
                       for j in range(3)) for i in range(3))


def mat_vec(a, v):
    return tuple(a[i][0] * v[0] + a[i][1] * v[1] + a[i][2] * v[2]
                 for i in range(3))


def side(v, coordinate, depth2):
    """+1 inside the cap v[coordinate] >= h |v|, -1 outside, 0 on the cut."""
    t = v[coordinate]
    if t.sign() <= 0:
        return -1
    norm = v[0] * v[0] + v[1] * v[1] + v[2] * v[2]
    return (t * t - Q3(depth2) * norm).sign()


def orbit_exact(n, m, depth2, start, limit):
    """Orbit of a direction under the two cap turns.  None if over limit."""
    turns = ((2, exact_turn(0, n), depth2[0]), (0, exact_turn(1, m), depth2[1]))
    v = tuple(c if isinstance(c, Q3) else Q3(c) for c in start)
    seen = {tuple(c.key() for c in v)}
    todo = [v]
    while todo:
        v = todo.pop()
        for coordinate, r, d2 in turns:
            s = side(v, coordinate, d2)
            if s == 0:
                raise ValueError("the point meets a cut")
            if s > 0:
                w = mat_vec(r, v)
                k = tuple(c.key() for c in w)
                if k not in seen:
                    if len(seen) >= limit:
                        return None
                    seen.add(k)
                    todo.append(w)
    return seen


def flood_stops(n, m, depth2, starts, limit=100000):
    """Number of arrangements of the pieces through the sample points starts."""
    turns = ((2, exact_turn(0, n), depth2[0]), (0, exact_turn(1, m), depth2[1]))
    one = exact_turn(0, 2)
    one = mat_mul(one, one)
    intern, mats, step = {}, [], {}

    def number(mat):
        k = tuple(c.key() for row in mat for c in row)
        if k not in intern:
            intern[k] = len(mats)
            mats.append(mat)
        return intern[k]

    pts = [tuple(c if isinstance(c, Q3) else Q3(c) for c in s) for s in starts]

    def move(t, i, g):
        k = (t, i, g)
        if k not in step:
            coordinate, r, d2 = turns[t]
            s = side(mat_vec(mats[g], pts[i]), coordinate, d2)
            if s == 0:
                raise ValueError("a sample point meets a cut")
            step[k] = number(mat_mul(r, mats[g])) if s > 0 else g
        return step[k]

    first = (number(one),) * len(pts)
    seen, todo = {first}, [first]
    while todo:
        state = todo.pop()
        for t in (0, 1):
            new = tuple(move(t, i, g) for i, g in enumerate(state))
            if new not in seen:
                if len(seen) >= limit:
                    return None
                seen.add(new)
                todo.append(new)
    return len(seen)


# ------------------------------------------------------- closure of the cuts
EPS = 1e-8


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def unit(a):
    r = sqrt(dot(a, a))
    return (a[0] / r, a[1] / r, a[2] / r)


def turn(axis, angle, v):
    c, s = cos(angle), sin(angle)
    k = cross(axis, v)
    d = dot(axis, v) * (1 - c)
    return tuple(c * v[i] + s * k[i] + d * axis[i] for i in range(3))


class Circle:
    def __init__(self, b, h):
        self.b, self.h = b, h
        self.r = sqrt(max(0.0, 1 - h * h))
        t = (1.0, 0.0, 0.0) if abs(b[0]) < 0.6 else (0.0, 1.0, 0.0)
        self.u = unit(cross(b, t))
        self.v = cross(b, self.u)
        self.arcs = []

    def point(self, t):
        c, s = self.r * cos(t), self.r * sin(t)
        return tuple(self.h * self.b[i] + c * self.u[i] + s * self.v[i]
                     for i in range(3))

    def angle(self, p):
        return atan2(dot(p, self.v), dot(p, self.u)) % (2 * pi)


class Cuts:
    """Arcs of circles on the sphere, closed under the turns of the grips."""

    def __init__(self, grips, limit=400):
        # a grip is (axis, depth h, angle of its turn)
        self.grips = [(unit(a), h, t) for a, h, t in grips]
        self.circles, self.index = [], {}
        self.limit, self.gap = limit, 1.0
        self.finite = self._close()

    def _circle(self, b, h):
        if h < -EPS or (abs(h) <= EPS and next(
                c for c in b if abs(c) > 1e-6) < 0):
            b, h = tuple(-c for c in b), -h
        k = tuple(round(c * 1e6) for c in b + (h,))
        for d in _near(k):
            if d in self.index:
                return self.index[d]
        c = Circle(b, h)
        self.index[k] = c
        self.circles.append(c)
        return c

    def _close(self):
        todo = []
        for a, h, _ in self.grips:
            todo.append((self._circle(a, h), 0.0, 2 * pi))
        while todo:
            circle, lo, hi = todo.pop()
            for lo, hi in _missing(circle.arcs, lo, hi):
                _insert(circle.arcs, lo, hi)
                marks = {lo, hi}
                for a, h, _ in self.grips:
                    for p in meet(circle.b, circle.h, a, h):
                        t = circle.angle(p)
                        if lo + EPS < t < hi - EPS:
                            marks.add(t)
                marks = sorted(marks)
                for s, e in zip(marks, marks[1:]):
                    if e - s < EPS:
                        continue
                    mid = circle.point((s + e) / 2)
                    for a, h, angle in self.grips:
                        d = dot(mid, a) - h
                        if d <= EPS:
                            continue
                        self.gap = min(self.gap, d)
                        for g in (angle, -angle):
                            new = self._circle(turn(a, g, circle.b), circle.h)
                            if len(self.circles) > self.limit:
                                return False
                            q = turn(a, g, mid)
                            c = new.angle(q)
                            w = (e - s) / 2
                            for x, y in ((c - w, c + w),):
                                if x < 0:
                                    todo.append((new, x + 2 * pi, 2 * pi))
                                    x = 0.0
                                if y > 2 * pi:
                                    todo.append((new, 0.0, y - 2 * pi))
                                    y = 2 * pi
                                todo.append((new, x, y))
        return True

    def pieces(self):
        """Number of regions of the sphere, by Euler's formula."""
        verts, pts = {}, []

        def vertex(p):
            k = tuple(round(c * 1e5) for c in p)
            for d in _near(k):
                if d in verts:
                    return verts[d]
            verts[k] = len(pts)
            pts.append(p)
            return verts[k]

        live = [c for c in self.circles if c.arcs]
        on = [dict() for _ in live]
        for i, c in enumerate(live):
            full = len(c.arcs) == 1 and c.arcs[0][1] - c.arcs[0][0] > 2 * pi - EPS
            if not full:
                for lo, hi in c.arcs:
                    for t in (lo, hi):
                        on[i][vertex(c.point(t))] = t % (2 * pi)
            for j in range(i):
                d = live[j]
                for p in meet(c.b, c.h, d.b, d.h):
                    s, t = c.angle(p), d.angle(p)
                    if _covers(c.arcs, s) and _covers(d.arcs, t):
                        v = vertex(p)
                        on[i][v] = s
                        on[j][v] = t
        edges, links = 0, []
        extra = 0
        for c, marks in zip(live, on):
            if not marks:
                extra += 1          # a whole circle met by nothing
                edges += 1
                continue
            order = sorted((t, v) for v, t in marks.items())
            for (s, v), (t, w) in zip(order, order[1:] +
                                      [(order[0][0] + 2 * pi, order[0][1])]):
                if _covers(c.arcs, ((s + t) / 2) % (2 * pi)):
                    edges += 1
                    links.append((v, w))
        parent = list(range(len(pts)))

        def root(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v
        for v, w in links:
            parent[root(v)] = root(w)
        parts = len({root(v) for v in range(len(pts))}) + extra
        return edges - (len(pts) + extra) + parts + 1


def _near(k):
    out = [()]
    for c in k:
        out = [o + (c + d,) for o in out for d in (0, -1, 1)]
    return out


def _missing(arcs, lo, hi):
    out = []
    for s, e in arcs:
        if e <= lo + EPS or s >= hi - EPS:
            continue
        if s > lo + EPS:
            out.append((lo, s))
        lo = max(lo, e)
    if hi - lo > EPS:
        out.append((lo, hi))
    return out


def _insert(arcs, lo, hi):
    arcs.append([lo, hi])
    arcs.sort()
    i = 0
    while i + 1 < len(arcs):
        if arcs[i + 1][0] <= arcs[i][1] + EPS:
            arcs[i][1] = max(arcs[i][1], arcs[i + 1][1])
            del arcs[i + 1]
        else:
            i += 1


def _covers(arcs, t):
    return any(s - 1e-6 <= x <= e + 1e-6 for s, e in arcs
               for x in (t, t - 2 * pi, t + 2 * pi))


def meet(a, h, b, k):
    """Points with x.a = h and x.b = k on the unit sphere."""
    c = dot(a, b)
    d = 1 - c * c
    if d < 1e-12:
        return []
    p, q = (h - k * c) / d, (k - h * c) / d
    base = tuple(p * a[i] + q * b[i] for i in range(3))
    rest = (1 - dot(base, base)) / d
    if rest < -1e-9:
        return []
    w = cross(a, b)
    s = sqrt(max(rest, 0.0))
    if s < 1e-6:
        return [base]
    return [tuple(base[i] + e * s * w[i] for i in range(3)) for e in (1, -1)]


def two_caps(alpha, h1, h2, n, m, limit=400):
    """Two caps with axes at angle alpha, depths h1, h2, turns 1/n, 1/m."""
    return Cuts([((0.0, 0.0, 1.0), h1, 2 * pi / n),
                 ((sin(alpha), 0.0, cos(alpha)), h2, 2 * pi / m)], limit)


# --------------------------------------------------------- critical depths
def half_width(alpha, h1, h2):
    """Largest angle at the first axis of a point of the lens."""
    s, t = acos(h1), cos(alpha) / h2 if h2 else 2.0
    if abs(t) < 1:
        s = min(s, acos(t))     # the tangent point lies inside the first cap
    x = (h2 - cos(alpha) * cos(s)) / (sin(alpha) * sin(s))
    return acos(max(-1.0, min(1.0, x)))


def spin_centre(alpha, n, m, i=1, j=1):
    """The point seen from the axes under the angles i*pi/n and j*pi/m."""
    p, q = i * pi / n, j * pi / m
    d = tuple(cos(q) * x + sin(q) * y for x, y in
              zip((-cos(alpha), 0.0, sin(alpha)), (0.0, 1.0, 0.0)))
    c = unit(cross((-sin(p), cos(p), 0.0),
                   cross((sin(alpha), 0.0, cos(alpha)), d)))
    return c if c[1] > 0 else tuple(-x for x in c)


def holds_centre(alpha, h1, h2, n, m, i=1, j=1):
    """Is the spin centre inside both caps?"""
    c = spin_centre(alpha, n, m, i, j)
    return c[2] > h1 and dot(c, (sin(alpha), 0.0, cos(alpha))) > h2


def in_range(alpha, h1, h2, n, m):
    """The range in which the two-cap theorem is an exact test."""
    return (min(h1, h2) > cos(alpha) and
            half_width(alpha, h1, h2) <= 2 * pi / n and
            half_width(alpha, h2, h1) <= 2 * pi / m)


def critical_depth(n, alpha=pi / 2):
    """Depth h* of two equal caps with turns 1/n: finite for h >= h*."""
    return 1 / sqrt(1 + (tan(alpha / 2) / cos(pi / n)) ** 2)


def spin_centre_depths(n, m):
    """Perpendicular axes: both caps hold the spin centre below these depths."""
    c1, c2 = 1 / tan(pi / n), 1 / tan(pi / m)
    r = sqrt(1 + c1 * c1 + c2 * c2)
    return c2 / r, c1 / r


# ------------------------------------------------------------ partial turns
def coincidences(axes, grip):
    """Exact stops of one grip among equal plane cuts with integer axes.

    Returns {other axis: [(cos, sin^2 sign, image axis)]}: the cosines of the
    angles that carry the cut of the other axis onto a cut of the family.
    """
    a = axes[grip]
    aa = sum(c * c for c in a)
    out = {}
    for i, b in enumerate(axes):
        if i == grip or tuple(-c for c in b) == a:
            continue
        ab = sum(x * y for x, y in zip(a, b))
        pb = [F(y) - F(ab, aa) * x for x, y in zip(a, b)]
        row = []
        for c in axes:
            if sum(x * y for x, y in zip(a, c)) != ab:
                continue
            pc = [F(y) - F(ab, aa) * x for x, y in zip(a, c)]
            top = sum(x * y for x, y in zip(pb, pc))
            row.append((top / sum(x * x for x in pb), c))
        out[b] = sorted(row)
    return out


def helicopter_axes():
    out = []
    for i in range(3):
        for j in range(i):
            for s in (1, -1):
                for t in (1, -1):
                    v = [0, 0, 0]
                    v[i], v[j] = s, t
                    out.append(tuple(v))
    return out


PARTIAL = ((F(2, 3), F(1, 3), F(2, 3)), (F(1, 3), F(2, 3), F(-2, 3)),
           (F(-2, 3), F(2, 3), F(1, 3)))   # about (1,1,0), cosine 1/3


def partial_denominators(k):
    """Largest denominator in each of the first k powers of PARTIAL."""
    one = tuple(tuple(F(int(i == j)) for j in range(3)) for i in range(3))
    out, g = [], one
    for _ in range(k):
        g = tuple(tuple(sum(PARTIAL[i][t] * g[t][j] for t in range(3))
                        for j in range(3)) for i in range(3))
        out.append(max(x.denominator for row in g for x in row))
    return out


def about(a, c, s):
    """Rotation about an axis a of squared length 2: cosine c, sine s*sqrt2."""
    x, y, z = a
    k = ((0, -z, y), (z, 0, -x), (-y, x, 0))
    return tuple(tuple((c if i == j else 0) + s * k[i][j] +
                       (1 - c) * F(a[i] * a[j], 2) for j in range(3))
                 for i in range(3))


# The loop of the note.  A and B are neighbouring edges of the cube.  Each of
# the two parts turns one grip partway, half-turns the other, and turns back.
A, B = (1, -1, 0), (0, -1, -1)
HALF_A, HALF_B = about(A, F(-1), F(0)), about(B, F(-1), F(0))
LOOP = ((B, about(B, F(-1, 3), F(-2, 3))), (A, HALF_A),
        (B, about(B, F(-1, 3), F(2, 3))),
        (A, about(A, F(1, 3), F(-2, 3))), (B, HALF_B),
        (A, about(A, F(1, 3), F(2, 3))))


def helicopter_loop(c=(4, -1, 0), inside=F(7, 2)):
    """Follow c.  Returns the path, the values x.a met, and the rotation."""
    v, path, values = tuple(F(x) for x in c), [], []
    g = tuple(tuple(F(int(i == j)) for j in range(3)) for i in range(3))
    for a, r in LOOP:
        d = sum(x * y for x, y in zip(a, v))
        values.append(d)
        if d > inside:
            v = tuple(sum(r[i][t] * v[t] for t in range(3)) for i in range(3))
            g = tuple(tuple(sum(r[i][t] * g[t][j] for t in range(3))
                            for j in range(3)) for i in range(3))
        path.append(v)
    return path, values, g


def tables():
    print("equal caps, perpendicular axes: \norder, critical depth, pieces just above, just below")
    for n in (3, 5, 6, 7, 8):
        h = critical_depth(n)
        a = two_caps(pi / 2, h + 1e-3, h + 1e-3, n, n)
        b = two_caps(pi / 2, h - 1e-2, h - 1e-2, n, n)
        print(n, round(h, 6), a.pieces(), "finite" if b.finite else
              "more than %d circles" % b.limit)
    print("perpendicular axes, equal depth h: n, m, h, circles, pieces")
    for n, m in ((3, 4), (3, 5), (4, 5), (4, 6), (5, 6)):
        low = min(spin_centre_depths(n, m))
        for h in (low - 1e-3, low + 1e-3, 0.68):
            k = two_caps(pi / 2, h, h, n, m)
            print(n, m, round(h, 4), len(k.circles),
                  k.pieces() if k.finite else "does not close")
    print("Helicopter Cube: cosines at which (1,1,0) frees its neighbours")
    axes = helicopter_axes()
    found = coincidences(axes, axes.index((1, 1, 0)))
    for b, row in sorted(found.items()):
        print(b, [str(c) for c, _ in row])
    path, values, g = helicopter_loop()
    print("loop", [tuple(map(int, v)) for v in path], "values",
          [int(d) for d in values], "trace", g[0][0] + g[1][1] + g[2][2])


if __name__ == "__main__":
    tables()
