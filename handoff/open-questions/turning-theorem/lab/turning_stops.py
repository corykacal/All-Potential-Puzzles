"""Where a partial turn of a twisty puzzle can stop so that another turn opens.

See research/universal/turning_stops.md for the theorem. Python 3.10+, standard library.

A cut is a circle on the ball: an axis through the center and a height h. The cap of the cut is the
side with x.axis > h. Turn i at angle t lets turn j open only if the turn carries some present cut
circle onto circle j. So the angle is the one between the projections of two axes along axis i, and
both axes have the same distance from axis i and the same depth.

Part 1 is exact. It works with numbers p + q*sqrt(5) and lists the stops of every standard system.
Part 2 is numeric. It carries the cut arcs of one position along and lists the next stops from it.

    python -B lab/turning_stops.py            the table of all standard axis systems
    python -B lab/turning_stops.py play       the next stops in a few Helicopter Cube positions
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import acos, atan2, cos, degrees, hypot, isclose, pi, radians, sin, sqrt
import sys


# ---------------------------------------------------------------- exact part

class Q5:
    """p + q*sqrt(5) with fractions p and q."""
    __slots__ = ("p", "q")

    def __init__(self, p=0, q=0):
        self.p, self.q = F(p), F(q)

    def __add__(self, o):
        o = q5(o)
        return Q5(self.p + o.p, self.q + o.q)

    def __neg__(self):
        return Q5(-self.p, -self.q)

    def __sub__(self, o):
        return self + (-q5(o))

    def __mul__(self, o):
        o = q5(o)
        return Q5(self.p * o.p + 5 * self.q * o.q, self.p * o.q + self.q * o.p)

    def __truediv__(self, o):
        o = q5(o)
        n = o.p * o.p - 5 * o.q * o.q
        return self * Q5(o.p / n, -o.q / n)

    def sign(self):
        a, b = self.p, self.q
        if a >= 0 and b >= 0:
            return int(a > 0 or b > 0)
        if a <= 0 and b <= 0:
            return -1
        bigger = a * a > 5 * b * b
        return (1 if a > 0 else -1) if bigger else (1 if b > 0 else -1)

    def __eq__(self, o):
        o = q5(o)
        return self.p == o.p and self.q == o.q

    def __hash__(self):
        return hash((self.p, self.q))

    def __float__(self):
        return float(self.p) + float(self.q) * sqrt(5)

    def __repr__(self):
        if not self.q:
            return str(self.p)
        root = ("" if abs(self.q) == 1 else f"{abs(self.q)}*") + "sqrt5"
        if not self.p:
            return ("-" if self.q < 0 else "") + root
        return f"{self.p}{'-' if self.q < 0 else '+'}{root}"


def q5(x):
    return x if isinstance(x, Q5) else Q5(x)


PHI = Q5(F(1, 2), F(1, 2))
ROUND = (1, 1, 1)


def dot(a, b, metric=ROUND):
    return sum((x * y * m for x, y, m in zip(a, b, metric)), Q5())


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def signed(v, turns):
    """All sign changes of the nonzero entries of v, in the given orders of the coordinates."""
    out = []
    for order in turns:
        w = [v[k] for k in order]
        for signs in product((1, -1), repeat=3):
            u = tuple(q5(x) * s for x, s in zip(w, signs))
            if u not in out:
                out.append(u)
    return out


CYCLE = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
ALL = tuple(permutations(range(3)))


def systems():
    """Axis directions of the regular solids. All axes of one system have the same length."""
    half = F(1, 2)
    corner4 = [tuple(map(q5, v)) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
    ico = signed((0, 1, PHI), CYCLE)
    return {
        "tetrahedron faces or corners": corner4,
        "cube faces, octahedron corners, tetrahedron edges": signed((1, 0, 0), CYCLE),
        "cube corners, octahedron faces": signed((1, 1, 1), ((0, 1, 2),)),
        "cube edges, octahedron edges": signed((1, 1, 0), ALL),
        "dodecahedron faces, icosahedron corners": ico,
        "icosahedron faces, dodecahedron corners":
            signed((1, 1, 1), ((0, 1, 2),)) + signed((0, PHI - 1, PHI), CYCLE),
        "dodecahedron edges, icosahedron edges":
            signed((1, 0, 0), CYCLE) + signed((half, PHI * half, (PHI - 1) * half), CYCLE),
    }


def stops_between(axes, i, sources, targets, metric=ROUND, flip=1):
    """Exact stops (cosine, sign of the sine) of turn i that carry a source axis to flip * target.

    Only pairs at one distance from axis i are used. The angle is measured around axis i."""
    a, size = axes[i], dot(axes[i], axes[i], metric)
    out = {}
    for k in sources:
        for j in targets:
            d = dot(a, axes[k], metric)
            goal = tuple(x * flip for x in axes[j])
            if d != dot(a, goal, metric):
                continue
            room = size * size - d * d
            if room == 0:
                continue
            c = (size * dot(axes[k], goal, metric) - d * d) / room
            out.setdefault((c, det(a, axes[k], goal).sign()), []).append((k, j))
    return out


def angle(stop):
    c, s = stop
    t = degrees(acos(max(-1.0, min(1.0, float(c)))))
    return -t if s < 0 else t


def classes(axes, i, metric=ROUND):
    """The other axes grouped by distance from axis i: {cosine of the distance: indices}."""
    size, out = dot(axes[i], axes[i], metric), {}
    for k, b in enumerate(axes):
        if k != i:
            out.setdefault(dot(axes[i], b, metric) / size, []).append(k)
    return dict(sorted(out.items(), key=lambda e: -float(e[0])))


def turns_keeping(axes, i, metric=ROUND):
    """Angles about axis i that carry the whole axis system to itself."""
    others = [k for k in range(len(axes)) if dot(axes[i], axes[k], metric)
              * dot(axes[i], axes[k], metric) != dot(axes[i], axes[i], metric) * dot(axes[i], axes[i], metric)]
    everything = stops_between(axes, i, others, others, metric)
    return {s for s, pairs in everything.items() if len({j for _, j in pairs}) == len(others)}


def table():
    rows = []
    for name, axes in systems().items():
        keep = turns_keeping(axes, 0)
        for cosine, members in classes(axes, 0).items():
            if cosine * cosine == 1:
                continue
            found = stops_between(axes, 0, members, members)
            near = degrees(acos(float(cosine)))
            rows.append(dict(system=name, axes=len(axes), cosine=cosine, distance=near, depth=near / 2,
                             members=len(members), stops=found, keep=keep,
                             between=sorted((s for s in found if s not in keep and s[1] >= 0), key=angle)))
    return rows


# -------------------------------------------------------------- numeric part

EPS = 1e-7


def fdot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def fcross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def unit(a):
    n = sqrt(fdot(a, a))
    return tuple(x / n for x in a)


def rotate(a, t, p):
    c, s, q = cos(t), sin(t), fcross(a, p)
    k = (1 - c) * fdot(a, p)
    return tuple(c * x + s * y + k * z for x, y, z in zip(p, q, a))


def frame(a):
    u = unit(fcross(a, (1, 0, 0) if abs(a[0]) < 0.9 else (0, 1, 0)))
    return u, fcross(a, u)


def clean(parts):
    """Joins overlapping intervals of angles inside one full circle [0, 2 pi]."""
    out = []
    for lo, hi in sorted(parts):
        if out and lo <= out[-1][1] + EPS:
            out[-1][1] = max(out[-1][1], hi)
        else:
            out.append([lo, hi])
    return [(lo, hi) for lo, hi in out if hi - lo > EPS]


def wrap(lo, hi):
    """The interval from lo to hi, cut where it passes the zero mark."""
    full = 2 * pi
    if hi - lo >= full - EPS:
        return [(0, full)]
    shift = (lo // full) * full
    lo, hi = lo - shift, hi - shift
    return [(lo, hi)] if hi <= full else [(lo, full), (0, hi - full)]


def meet(a, b):
    return clean((max(p, r), min(q, s)) for p, q in a for r, s in b if min(q, s) - max(p, r) > EPS)


def minus(a, b):
    edge = [0.0] + [x for part in clean(b) for x in part] + [2 * pi]
    return meet(a, [(edge[k], edge[k + 1]) for k in range(0, len(edge), 2) if edge[k + 1] - edge[k] > EPS])


class Circle:
    """A cut circle with the arcs on which pieces are separated at present."""

    def __init__(self, axis, height, arcs):
        self.axis, self.height, self.arcs = axis, height, arcs

    def same(self, axis, height):
        return any(abs(self.height - e * height) < EPS
                   and all(abs(x - e * y) < EPS for x, y in zip(self.axis, axis)) for e in (1, -1))

    def inside(self, cap):
        """The arcs of this circle strictly inside a cap, as angles around the axis of the circle."""
        axis, height = cap
        u, v = frame(self.axis)
        r = sqrt(1 - self.height ** 2)
        x, y = r * fdot(u, axis), r * fdot(v, axis)
        reach, need = hypot(x, y), height - self.height * fdot(self.axis, axis)
        if reach < EPS:
            return [(0, 2 * pi)] if need < -EPS else []
        if need <= -reach + EPS:
            return [(0, 2 * pi)]
        if need >= reach - EPS:
            return []
        mid, half = atan2(y, x), acos(need / reach)
        return wrap(mid - half, mid + half)

    def angle_of(self, p):
        u, v = frame(self.axis)
        return atan2(fdot(v, p), fdot(u, p)) % (2 * pi)

    def moved(self, a, t, arcs):
        """These arcs of the circle after a turn about a."""
        u, _ = frame(self.axis)
        new = Circle(rotate(a, t, self.axis), self.height, [])
        shift = new.angle_of(rotate(a, t, u))
        new.arcs = clean(x for lo, hi in arcs for x in wrap(lo + shift, hi + shift))
        return new


class Position:
    """A position of a puzzle whose turns are the caps (axis, height).

    The data are exactly what the theorem asks for: the present cut circles and, on each of them, the
    arcs where pieces are separated. The history is kept for an independent check."""

    def __init__(self, caps):
        self.caps = [(unit(tuple(map(float, a))), h) for a, h in caps]
        self.circles, self.history = [], []
        for a, h in self.caps:
            self.add(Circle(a, h, [(0, 2 * pi)]))

    def add(self, c):
        if not c.arcs:
            return
        for old in self.circles:
            if old.same(c.axis, c.height):
                side = 1 if fdot(old.axis, c.axis) > 0 else -1
                u, _ = frame(c.axis)
                shift = old.angle_of(u)
                move = [(shift + lo, shift + hi) if side > 0 else (shift - hi, shift - lo) for lo, hi in c.arcs]
                old.arcs = clean(old.arcs + [x for lo, hi in move for x in wrap(lo, hi)])
                return
        self.circles.append(c)

    def find(self, axis, height):
        return next((c for c in self.circles if c.same(axis, height)), None)

    def is_open(self, j):
        c = self.find(*self.caps[j])
        return c is not None and not minus([(0, 2 * pi)], c.arcs)

    def turned(self, i, t):
        """The position after turn i by t radians. The turn must be open."""
        if not self.is_open(i):
            raise ValueError("this turn is blocked")
        a, h = self.caps[i]
        new = Position.__new__(Position)
        new.caps, new.circles, new.history = self.caps, [], self.history + [(i, t)]
        for c in self.circles:
            cut = c.inside((a, h))
            new.add(Circle(c.axis, c.height, minus(c.arcs, cut)))
            new.add(c.moved(a, t, meet(c.arcs, cut)))
        return new

    def free(self, i, j):
        """True if turn i never changes whether turn j is open: circle j misses cap i or shares its axis."""
        (a, h), (b, k) = self.caps[i], self.caps[j]
        return abs(abs(fdot(a, b)) - 1) < EPS or not Circle(b, k, []).inside((a, h))

    def next_stops(self, i):
        """All angles at which turn i, now open, opens a turn that it can block: {degrees: turns}.

        The first list needs only the circles. The second test looks at the arcs."""
        if not self.is_open(i):
            return {}
        a, h = self.caps[i]
        out = {}
        for j, (b, k) in enumerate(self.caps):
            if self.free(i, j):
                continue
            target = Circle(b, k, [])
            outside = minus([(0, 2 * pi)], target.inside((a, h)))
            here = self.find(b, k)
            if here is None or minus(outside, here.arcs):
                continue
            for c in self.circles:
                for e in (1, -1):
                    goal = tuple(e * x for x in b)
                    if abs(c.height - e * k) > EPS or abs(fdot(a, c.axis) - fdot(a, goal)) > EPS:
                        continue
                    if minus(c.inside((a, h)), c.arcs):
                        continue
                    d = fdot(a, goal)
                    t = atan2(fdot(a, fcross(c.axis, goal)), fdot(c.axis, goal) - d * d)
                    t = round(degrees(t), 6) + 0.0
                    out.setdefault(180.0 if t == -180 else t, set()).add(j)
        return dict(sorted(out.items()))

    def wall_error(self, p, skip=0):
        """Distance from p to the nearest wall, found by taking p back through the history alone.

        It uses no circles or arcs, so it checks the methods above independently."""
        best = 9.0
        for i, t in reversed(self.history):
            a, h = self.caps[i]
            best = min(best, abs(fdot(a, p) - h))
            if fdot(a, p) > h:
                p = rotate(a, -t, p)
        return min([best] + [abs(fdot(a, p) - h) for a, h in self.caps])

    def crossed(self, j, samples=181):
        """The largest distance from a point of circle j to a wall. Zero means that turn j is open."""
        b, k = self.caps[j]
        u, v = frame(b)
        r = sqrt(1 - k * k)
        ring = (2 * pi * (n + 0.37) / samples for n in range(samples))
        return max(self.wall_error(tuple(k * x + r * (cos(w) * y + sin(w) * z) for x, y, z in zip(b, u, v)))
                   for w in ring)


def helicopter(radius=36.0):
    h = cos(radians(radius))
    return Position([(tuple(map(float, a)), h) for a in systems()["cube edges, octahedron edges"]])


def show_table():
    last = None
    for r in table():
        if r["system"] != last:
            last = r["system"]
            own = ", ".join(f"{angle(s):.2f}" for s in sorted(r["keep"], key=angle) if s[1] >= 0)
            print(f"\n{last}: {r['axes']} axes, turns of the whole system about one axis: {own}")
        between = ", ".join(f"{angle(s):.2f} (cos {s[0]})" for s in r["between"]) or "none"
        print(f"  {r['members']:2d} axes at {r['distance']:7.3f} (cos {r['cosine']}), met when the cap is wider than "
              f"{r['depth']:6.3f}. Stops in between: {between}")


def show_play():
    p = helicopter()
    names = ["".join("+0-"[1 - int(round(x * sqrt(2)))] for x in a) for a, _ in p.caps]
    i = names.index("++0")
    print("start, turn ++0:", {t: [names[j] for j in js] for t, js in p.next_stops(i).items()})
    p = p.turned(i, acos(1 / 3))
    for j in range(len(names)):
        if p.is_open(j) and not p.free(i, j):
            print("after 70.53, turn", names[j], {t: len(js) for t, js in p.next_stops(j).items()})


if __name__ == "__main__":
    show_play() if sys.argv[1:] == ["play"] else show_table()
