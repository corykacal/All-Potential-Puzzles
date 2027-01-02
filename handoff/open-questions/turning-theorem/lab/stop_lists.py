#!/usr/bin/env python3
"""Every position and every in-between stop of a twisty puzzle, in exact arithmetic.

THE MODEL
  Turn i has an axis a_i and moves the part with a_i . x > d_i, its cap. It is OPEN when no piece crosses
  the cut a_i . x = d_i. An open turn may go by any angle.
  Puzzle  a sphere cut along circles, or a ball with cone-shaped cuts. Caps never stick out.
  Solid   a convex body with flat cuts. Turned pieces may stick out of the old outline and block others.
  A SHAPE is the set of places that are filled. Colors are ignored and pieces of one outline are alike. With
  labels=True each piece also keeps its name and remembers how it is turned.
  Two turns CROSS when their circles on the ball cross in two points. All other pairs must have caps that do
  not overlap. The program refuses nested caps on different axes, because there a list need not exist.

THE LIST
  Turn i stands at a MATCH when the pieces in its cap leave the cut of some crossing turn free. Then an edge of
  such a piece lies on that cut, so finitely many angles have to be tried. The list holds every shape reached
  by turns that end at a match. A BRANCH is a shape with two open turns that cross. Every play with any partial
  turns is a play in the list with no more turns. See research/universal/stop_lists.md for statement and
  proof, and proofs/StopLists.lean.
  stops='home' follows the rule of the published counts instead: every axis has the fixed stops of the start
  and a free turn may stop at each of them, also when that frees nothing. USE THIS FOR A Solid, then trim(g):
  pieces that stick out also block cuts that do not cross on the ball, and the match rule does not look there.
  missed_gaps(g) checks that the fixed stops are enough for those cuts.

NUMBERS
  Coordinates are fractions, or members of one field Q(sqrt k) through the class Root. To stay with fractions
  take any basis and give its table of dot products (gram). Every decision about openness, equality and matches
  is exact. Floats appear when an angle is printed and when corners are put in order along a circle, where the
  program stops if two are closer than 1e-7.

USE
  from stop_lists import *
  p = helicopter_solid()             # or Puzzle(axes, depth, ...), Solid(axes, depth, body, ...)
  g = explore(p)                     # breadth-first: g.depth is {state: turns from the start}
  g.ex.open_turns(s), g.ex.moves(s)  # a state s is a whole number whose bits are places
  g.path(s)                          # shortest play to s as (turn, motion, state after it)
  g.ex.angle(i, motion)              # its angle in degrees
  count_up_to_symmetry(g)            # (up to rotations and mirrors, up to rotations, {symmetries: shapes})
  python3 -B lab/stop_lists.py       # the table in the note, about a minute and 200 MB
"""
from fractions import Fraction as F
from math import acos, atan2, degrees, hypot, pi, radians, sqrt
import itertools
import time


# ---------------------------------------------------------------- numbers

class Root:
    """p + q*sqrt(k) with fractions p, q and one fixed whole k that is not a square."""
    __slots__ = ('p', 'q', 'k')

    def __init__(self, p, q=0, k=5):
        self.p, self.q, self.k = F(p), F(q), k

    def _c(self, o):
        return o if isinstance(o, Root) else Root(o, 0, self.k)

    def __add__(self, o):
        o = self._c(o)
        return Root(self.p + o.p, self.q + o.q, self.k)
    __radd__ = __add__

    def __neg__(self):
        return Root(-self.p, -self.q, self.k)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return Root(self.p * o.p + self.q * o.q * self.k, self.p * o.q + self.q * o.p, self.k)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = self._c(o)
        n = o.p * o.p - self.k * o.q * o.q
        return self * Root(o.p / n, -o.q / n, self.k)

    def __rtruediv__(self, o):
        return self._c(o) / self

    def sign(self):
        p, q = self.p, self.q
        if q == 0:
            return (p > 0) - (p < 0)
        if p == 0:
            return 1 if q > 0 else -1
        if (p > 0) == (q > 0):
            return 1 if p > 0 else -1
        big = p * p > q * q * self.k
        return (1 if p > 0 else -1) if big else (1 if q > 0 else -1)

    def __eq__(self, o):
        o = self._c(o)
        return self.p == o.p and self.q == o.q

    def __hash__(self):
        return hash(self.p) if self.q == 0 else hash((self.p, self.q))

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __le__(self, o):
        return (self - o).sign() <= 0

    def __ge__(self, o):
        return (self - o).sign() >= 0

    def __float__(self):
        return float(self.p) + float(self.q) * sqrt(self.k)

    def __repr__(self):
        return f'({self.p}+{self.q}r{self.k})'


def sgn(x):
    return x.sign() if isinstance(x, Root) else (x > 0) - (x < 0)


def sign_root(a, b, w):
    """Sign of a + b*sqrt(w), w >= 0, exactly."""
    sa, sb = sgn(a), sgn(b) if sgn(w) else 0
    if sa == 0 or sb == 0 or sa == sb:
        return sa or sb
    return sa if sgn(a * a - b * b * w) > 0 else (0 if a * a == b * b * w else sb)


def num(x):
    return x if isinstance(x, Root) else F(x)


# ---------------------------------------------------------------- geometry

class Space:
    """Three-space with an exact table of dot products and a sphere of squared radius rr."""

    def __init__(self, gram=None, rr=1):
        g = gram or ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        self.g = tuple(tuple(num(x) for x in r) for r in g)
        self.rr = num(rr)
        self.one = tuple(tuple(F(int(i == j)) for j in range(3)) for i in range(3))

    def low(self, u):
        return tuple(sum(self.g[i][j] * u[j] for j in range(3)) for i in range(3))

    def dot(self, u, v):
        w = self.low(v)
        return u[0] * w[0] + u[1] * w[1] + u[2] * w[2]

    def normal(self, u, v):
        """A vector at right angles to u and v. Its direction follows one fixed handedness."""
        a, b = self.low(u), self.low(v)
        return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

    def turn(self, a, b, c):
        """The rotation about a that carries b to c. Needs a.b = a.c, b.b = c.c, b not along a."""
        if b == c:
            return self.one
        n1, n2 = self.normal(a, b), tuple(x - y for x, y in zip(b, c))
        return mul(self.mirror(n2), self.mirror(n1))

    def mirror(self, n):
        low, q = self.low(n), self.dot(n, n)
        return tuple(tuple(self.one[i][j] - 2 * n[i] * low[j] / q for j in range(3)) for i in range(3))

    def meet(self, c1, c2):
        """Points where two circles (a, d) cross: [(u, n, w)] for u + n sqrt(w) and u - n sqrt(w).
        Returns 2, 1 (touch), 0 (apart) or -1 (same axis) with the point data."""
        (a, d), (b, e) = c1, c2
        aa, ab, bb = self.dot(a, a), self.dot(a, b), self.dot(b, b)
        det = aa * bb - ab * ab
        if sgn(det) == 0:
            return -1, None
        x, y = (d * bb - e * ab) / det, (e * aa - d * ab) / det
        u = tuple(x * p + y * q for p, q in zip(a, b))
        n = self.normal(a, b)
        w = (self.rr - self.dot(u, u)) / self.dot(n, n)
        s = sgn(w)
        return (2 if s > 0 else 1 if s == 0 else 0), (u, n, w)


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def act(m, v):
    return tuple(m[i][0] * v[0] + m[i][1] * v[1] + m[i][2] * v[2] for i in range(3))


def neg(v):
    return tuple(-x for x in v)


def same_circle(c1, c2):
    return c1 == c2 or (c1[0] == neg(c2[0]) and c1[1] == -c2[1])


class Puzzle:
    """axes     list of axis vectors. Cuts that can be carried onto each other need axes of one length.
    depth    one number or a list: turn i moves the part with a_i . x > d_i.
    gram     table of dot products of the basis (default: ordinary coordinates).
    rr       squared radius of the sphere.
    extra    further cuts (axis, depth) that are not turns.
    glue     list of groups of cells to join into one piece. Each cell is named by its set of caps,
             for example {0, 2} for the part inside caps 0 and 2 only. Extra cuts count on from the turns.
    names    names of the turns.
    """

    def __init__(self, axes, depth=1, gram=None, rr=1, extra=(), glue=(), names=None, title=''):
        self.sp = Space(gram, rr)
        self.m = len(axes)
        ds = list(depth) if isinstance(depth, (list, tuple)) else [depth] * self.m
        self.cuts = [(tuple(num(x) for x in a), num(d)) for a, d in zip(axes, ds)]
        self.cuts += [(tuple(num(x) for x in a), num(d)) for a, d in extra]
        self.names = list(names) if names else [str(i) for i in range(self.m)]
        self.title = title
        for a, d in self.cuts:
            if sgn(d * d - self.sp.dot(a, a) * self.sp.rr) >= 0:
                raise ValueError('a cut misses the sphere')
        self._pairs()
        self._arrange()
        self._glue(glue)

    # how turns meet
    def _pairs(self):
        sp, m = self.sp, self.m
        self.crossing = [[False] * m for _ in range(m)]
        for i, j in itertools.combinations(range(m), 2):
            kind, _ = sp.meet(self.cuts[i], self.cuts[j])
            if kind == 2:
                self.crossing[i][j] = self.crossing[j][i] = True
            elif kind >= 0:
                # not crossing: is the middle of each cap outside the other?
                if self._nested(i, j):
                    raise ValueError(f'caps {i} and {j} are nested on different axes: shapes may come in '
                                     'endless families, so there is no finite list')
        self.cross_list = [[j for j in range(m) if self.crossing[i][j]] for i in range(m)]

    def _nested(self, i, j):
        """For circles that do not cross: do the caps overlap?"""
        sp = self.sp
        # a_j.x on circle i runs over m +- r. Caps are apart when circle i is outside D_j and circle j outside D_i.
        return self.circle_side(self.cuts[i], self.cuts[j]) > 0 or self.circle_side(self.cuts[j], self.cuts[i]) > 0

    def circle_side(self, c, e):
        """c, e circles that do not cross. +1 if c lies in the cap of e, -1 if outside (touching allowed),
        0 if they are the same circle."""
        sp = self.sp
        (a, d), (b, h) = c, e
        aa = sp.dot(a, a)
        ab = sp.dot(a, b)
        mid = ab * d / aa - h
        rad2 = (sp.dot(b, b) - ab * ab / aa) * (sp.rr - d * d / aa)
        lo, hi = sign_root(mid, -1, rad2), sign_root(mid, 1, rad2)
        if lo >= 0 and hi > 0:
            return 1
        if hi <= 0 and lo < 0:
            return -1
        if lo == 0 and hi == 0:
            return 0
        raise ValueError('circles cross')

    # the cells of the starting cut pattern
    def _arrange(self):
        sp, cuts = self.sp, self.cuts
        n = len(cuts)
        for c1, c2 in itertools.combinations(range(n), 2):
            if same_circle(cuts[c1], cuts[c2]):
                raise ValueError(f'cuts {c1} and {c2} are the same circle')
        # corners: every point where circles meet, as (i, j, +-1); merge equal points
        self.points = []      # (u, n, w, s)
        on = [[] for _ in range(n)]
        for i, j in itertools.combinations(range(n), 2):
            kind, data = sp.meet(cuts[i], cuts[j])
            if kind <= 0:
                continue
            for s in ((1, -1) if kind == 2 else (0,)):
                p = data + (s,)
                hit = [k for k, q in enumerate(self.points) if self.same_point(p, q)]
                k = hit[0] if hit else len(self.points)
                if not hit:
                    self.points.append(p)
                for c in (i, j):
                    if k not in on[c]:
                        on[c].append(k)
        # the patches beside each arc, and which circles bound which patch
        bound = {}            # sign vector -> set of bounding circles
        arcs = 0
        for c in range(n):
            pts = on[c]
            arcs += max(1, len(pts))
            for k in pts or [None]:
                sv = []
                for e in range(n):
                    if e == c:
                        sv.append(0)
                    elif k is None:
                        s = self.circle_side(cuts[c], cuts[e])
                        sv.append(s)
                    else:
                        sv.append(self.just_after(self.points[k], cuts[c], cuts[e]))
                for s in (1, -1):
                    v = tuple(s if e == c else x for e, x in enumerate(sv))
                    bound.setdefault(v, set()).add(c)
        # count faces by Euler: V - E + F = 1 + number of parts of the drawing
        par = list(range(n))

        def find(x):
            while par[x] != x:
                x = par[x]
            return x
        loops = sum(1 for c in range(n) if not on[c])
        for c1, c2 in itertools.combinations(range(n), 2):
            if set(on[c1]) & set(on[c2]):
                par[find(c1)] = find(c2)
        parts = len({find(c) for c in range(n)})
        faces = 1 + parts - (len(self.points) + loops) + arcs
        if faces != len(bound):
            self._one_patch_each(on, bound, parts)
        self.cells = sorted(bound, key=lambda v: [-x for x in v])
        self.bound = bound

    def _one_patch_each(self, on, bound, parts):
        """Two patches lie in the same caps. That is harmless only for patches outside every cap: they
        never move and count as one fixed piece. Check that the repeats are all of that sort."""
        sp, cuts, n = self.sp, self.cuts, len(self.cuts)
        outside = tuple([-1] * n)
        ends = {}                       # patch -> list of (corner, corner) for its edges
        for c in range(n):
            if not on[c]:
                raise ValueError('patches with the same caps beside a separate circle: not supported')
            a = cuts[c][0]
            base = self._float(self.points[on[c][0]])
            def turn_angle(k):
                # position along circle c in the direction used by just_after
                x = self._float(self.points[k])
                fa = [float(t) for t in a]
                na = self._fdot(fa, fa)
                mid = [self._fdot(fa, base) / na * t for t in fa]
                u = [p - q for p, q in zip(base, mid)]
                v = [p - q for p, q in zip(x, mid)]
                w = self._fnormal(fa, u)
                return atan2(self._fdot(v, w) / sqrt(self._fdot(w, w)), self._fdot(v, u) / sqrt(self._fdot(u, u))) % 6.283185307179586
            order = sorted((0.0 if k == on[c][0] else turn_angle(k), k) for k in on[c])
            gaps = [q[0] - p[0] for p, q in zip(order, order[1:])] + [6.283185307179586 - order[-1][0]]
            if min(gaps) < 1e-7:
                raise ValueError('two corners are too close to order safely')
            for (_, k), (_, l) in zip(order, order[1:] + order[:1]):
                for s in (1, -1):
                    v = tuple(s if e == c else self.just_after(self.points[k], cuts[c], cuts[e]) for e in range(n))
                    ends.setdefault(v, []).append((k, l))
        for v, es in ends.items():
            if v == outside:
                continue
            count = {}
            for k, l in es:
                count[k] = count.get(k, 0) + 1
                count[l] = count.get(l, 0) + 1
            reach, todo = {es[0][0]}, [es[0][0]]
            while todo:
                x = todo.pop()
                for k, l in es:
                    for y, z in ((k, l), (l, k)):
                        if y == x and z not in reach:
                            reach.add(z)
                            todo.append(z)
            if set(count) != reach or any(x != 2 for x in count.values()):
                raise ValueError(f'two patches lie in the same caps {[i for i, s in enumerate(v) if s > 0]}, '
                                 'which this program does not separate')

    def _float(self, p):
        u, n, w, s = p
        r = s * sqrt(float(w)) if s else 0.0
        return [float(a) + r * float(b) for a, b in zip(u, n)]

    def _fdot(self, u, v):
        return sum(float(self.sp.g[i][j]) * u[i] * v[j] for i in range(3) for j in range(3))

    def _fnormal(self, u, v):
        g = [[float(x) for x in r] for r in self.sp.g]
        a = [sum(g[i][j] * u[j] for j in range(3)) for i in range(3)]
        b = [sum(g[i][j] * v[j] for j in range(3)) for i in range(3)]
        return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]

    def same_point(self, p, q):
        sp = self.sp
        (u, n, w, s), (u2, n2, w2, s2) = p, q
        for k in range(3):
            # u_k - u2_k + s n_k sqrt(w) - s2 n2_k sqrt(w2) = 0 ?
            d = u[k] - u2[k]
            a, b = s * n[k], s2 * n2[k]
            # a sqrt(w) - b sqrt(w2) = -d
            sa, sb = sgn(a) if sgn(w) else 0, sgn(b) if sgn(w2) else 0
            l2, r2 = a * a * w, b * b * w2
            # both sides squared: l2 + r2 - 2 a b sqrt(w w2) = d^2
            if sign_root(l2 + r2 - d * d, -2 * a * b, w * w2) != 0:
                return False
            # sign of a sqrt(w) - b sqrt(w2)
            left = (sa or -sb) if sa != sb else sa * sgn(l2 - r2)
            if sa == 0 and sb == 0:
                left = 0
            if left != -sgn(d):
                return False
        return True

    def value(self, p, c):
        """Sign of a.p - d for a corner p."""
        u, n, w, s = p
        a, d = c
        return sign_root(self.sp.dot(a, u) - d, s * self.sp.dot(a, n), w)

    def just_after(self, p, c, e):
        """Side of circle e on which circle c runs just after its point p (fixed direction of travel)."""
        v = self.value(p, e)
        if v:
            return v
        # derivative of b.x along the direction a x p, which is proportional to normal(b, a) . p
        u, n, w, s = p
        t = self.sp.normal(e[0], c[0])
        v = sign_root(self.sp.dot(t, u), s * self.sp.dot(t, n), w)
        if v:
            return v
        return self.circle_side(c, e)          # the circles touch at p

    def _glue(self, glue):
        names = {frozenset(i for i, s in enumerate(v) if s > 0): k for k, v in enumerate(self.cells)}
        self.cell_names = {k: n for n, k in names.items()}
        if len(names) != len(self.cells):
            raise ValueError('two cells lie in the same caps')
        owner = {}
        groups = []
        for g in glue:
            ids = [names[frozenset(x)] for x in g]
            groups.append(ids)
            owner.update({i: 1 for i in ids})
        groups += [[k] for k in range(len(self.cells)) if k not in owner]
        self.pieces = sorted(groups)

    def outline(self, v, g):
        """What tells one place of a patch from another: its edge circles, each with its side."""
        return frozenset((act(g, self.cuts[k][0]) if v[k] > 0 else neg(act(g, self.cuts[k][0])),
                          v[k] * self.cuts[k][1]) for k in self.bound[v])

    # does circle c (given in the home frame) cross patch v?  returns 'x', +1 (inside the cap) or -1
    def patch_side(self, v, c):
        sp, cuts = self.sp, self.cuts
        for k, s in enumerate(v):
            if cuts[k] == c:
                return s
            if same_circle(cuts[k], c):
                return -s
        pts = []
        for k, s in enumerate(v):
            kind, data = sp.meet(c, cuts[k])
            if kind == 2:
                pts += [data + (1,), data + (-1,)]
            else:
                side = self.circle_side(c, cuts[k])
                if side != s:            # the whole circle is outside this patch
                    return self._rest(v, c)
        ok = not pts
        for p in pts:
            if all(self.just_after(p, c, cuts[k]) == s for k, s in enumerate(v)):
                ok = True
                break
        return 'x' if ok else self._rest(v, c)

    def _rest(self, v, c):
        """The patch misses circle c, so it lies on one side. Look at one of its edges."""
        sp, cuts = self.sp, self.cuts
        for k in sorted(self.bound[v]):
            others = [e for e in range(len(cuts)) if e != k]
            pts = []
            for e in others + ['c']:
                circ = c if e == 'c' else cuts[e]
                kind, data = sp.meet(cuts[k], circ)
                if kind == 2:
                    pts += [data + (1,), data + (-1,)]
                elif kind == 1:
                    pts += [data + (0,)]
            if not pts:
                return self.circle_side(cuts[k], c)
            for p in pts:
                if all(self.just_after(p, cuts[k], cuts[e]) == v[e] for e in others):
                    s = self.just_after(p, cuts[k], c)
                    if s:
                        return s
        raise AssertionError('no edge found')


class Solid(Puzzle):
    """The same turns on a real solid with FLAT cuts. The body is a convex solid, given by faces (n, h)
    for n . x <= h. Pieces are its convex cells. Turn i is open when no piece crosses the plane
    a_i . x = d_i, also where pieces stick out of the starting outline.

    Matches are taken from the ball of squared radius rr around the center. It must lie inside the body,
    so it stays filled. The parts outside it can only block turns.

    keep     None, or a test on the set of caps of a cell. Cells that fail it are left out of the puzzle."""

    def __init__(self, axes, depth, body, gram=None, rr=1, extra=(), glue=(), names=None, title='', keep=None):
        self.body = [(tuple(num(x) for x in n), num(h)) for n, h in body]
        self.keep = keep
        super().__init__(axes, depth, gram, rr, extra, glue, names, title)

    def _arrange(self):
        sp, cuts = self.sp, self.cuts
        for n, h in self.body:
            if sgn(h * h - sp.dot(n, n) * sp.rr) < 0:
                raise ValueError('the filled ball does not fit inside the body')
        low = [sp.low(n) for n, _ in self.body]
        cells = [((), list(zip(low, [h for _, h in self.body])), None)]
        cells = [((), cells[0][1], self._corners(cells[0][1]))]
        for a, d in cuts:
            la = sp.low(a)
            out = []
            for v, walls, pts in cells:
                side = [sgn(la[0] * p[0] + la[1] * p[1] + la[2] * p[2] - d) for p in pts]
                up, down = any(x > 0 for x in side), any(x < 0 for x in side)
                if up and down:
                    w1 = walls + [(neg(la), -d)]
                    w2 = walls + [(la, d)]
                    out += [(v + (1,), w1, self._corners(w1)), (v + (-1,), w2, self._corners(w2))]
                else:
                    out.append((v + (1 if up else -1,), walls, pts))
            cells = out
        if self.keep:
            cells = [c for c in cells if self.keep({i for i, s in enumerate(c[0]) if s > 0})]
        cells.sort(key=lambda c: [-x for x in c[0]])
        self.points = sorted({p for c in cells for p in c[2]}, key=repr)
        self.cells = [c[0] for c in cells]
        self.corners = {c[0]: c[2] for c in cells}
        self.bound = {}
        for v, _, pts in cells:
            self.bound[v] = {k for k, (a, d) in enumerate(cuts) if sum(sp.dot(a, p) == d for p in pts) >= 3}

    def _corners(self, walls):
        out = set()
        for (a, x), (b, y), (c, z) in itertools.combinations(walls, 3):
            bc = (b[1] * c[2] - b[2] * c[1], b[2] * c[0] - b[0] * c[2], b[0] * c[1] - b[1] * c[0])
            det = a[0] * bc[0] + a[1] * bc[1] + a[2] * bc[2]
            if sgn(det) == 0:
                continue
            ca = (c[1] * a[2] - c[2] * a[1], c[2] * a[0] - c[0] * a[2], c[0] * a[1] - c[1] * a[0])
            ab = (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
            p = tuple((x * bc[i] + y * ca[i] + z * ab[i]) / det for i in range(3))
            if all(sgn(w[0] * p[0] + w[1] * p[1] + w[2] * p[2] - h) <= 0 for w, h in walls):
                out.add(p)
        return sorted(out, key=repr)

    def patch_side(self, v, c):
        la, d = self.sp.low(c[0]), c[1]
        side = {sgn(la[0] * p[0] + la[1] * p[1] + la[2] * p[2] - d) for p in self.corners[v]}
        if 1 in side and -1 in side:
            return 'x'
        return 1 if 1 in side else -1

    def outline(self, v, g):
        return frozenset(act(g, p) for p in self.corners[v])


# ---------------------------------------------------------------- places

class Explorer:
    """Tables of the places that pieces can take, filled on demand. A state is a whole number whose
    bits are place numbers."""

    def __init__(self, puzzle, labels=False, stops='match'):
        self.p = puzzle
        self.labels = labels
        self.stops = stops
        self.key = {}
        self.where = []                  # place -> (piece, motion)
        m = puzzle.m
        self.inside = [0] * m            # masks of places inside cap i
        self.across = [0] * m            # masks of places that cross circle i
        self.edges_at = []               # place -> list of circles bounding it
        self.motion, self.motion_no = [], {}
        self.turned = []                 # motion number -> {place: place after it}
        self.tries = [dict() for _ in range(m)]
        self.match_cache = [dict() for _ in range(m)]
        one = puzzle.sp.one
        self.start = 0
        self.home = []
        for q in range(len(puzzle.pieces)):
            k = self.place(q, one)
            self.home.append(k)
            self.start |= 1 << k
        if stops == 'home':
            self._home_stops()

    def _home_stops(self):
        """The rule of the published counts: every axis has one fixed set of stops, the matches of the
        starting shape. A free turn goes to any of them, also when nothing new opens there. The piece that
        lies in cap i alone shows how far turn i stands."""
        pz = self.p
        name = {pz.cell_names[c]: q for q, cells in enumerate(pz.pieces) for c in cells}
        self.dial = []
        for i in range(pz.m):
            k = self.home[name[frozenset([i])]]
            all_stops = sorted(self.matches(i, self.start & self.inside[i]), key=repr)
            at = {self.turn_place(k, r): r for r in all_stops}
            self.dial.append((sum(1 << x for x in at), at, all_stops))
        self.home_cache = {}

    def _home_moves(self, i, content):
        got = self.home_cache.get((i, content))
        if got is None:
            mask, at, all_stops = self.dial[i]
            back = inverse(self.p.sp, at[(content & mask).bit_length() - 1])
            got = [(mul(r, back), self.turn_mask(content, mul(r, back))) for r in all_stops]
            got = self.home_cache[(i, content)] = [x for x in got if x[1] != content]
        return got

    def place(self, q, g):
        pz = self.p
        name = []
        for cell in pz.pieces[q]:
            v = pz.cells[cell]
            name.append(pz.outline(v, g))
        name = (q, g) if self.labels else frozenset(name)
        k = self.key.get(name)
        if k is not None:
            return k
        k = self.key[name] = len(self.where)
        self.where.append((q, g))
        back = inverse(pz.sp, g)
        for i in range(pz.m):
            a, d = pz.cuts[i]
            c = (act(back, a), d)
            sides = {pz.patch_side(pz.cells[cell], c) for cell in pz.pieces[q]}
            if sides == {1}:
                self.inside[i] |= 1 << k
            elif sides != {-1}:
                self.across[i] |= 1 << k
        seen = set()
        for cell in pz.pieces[q]:
            v = pz.cells[cell]
            for e in pz.bound[v]:
                seen.add((act(g, pz.cuts[e][0]), pz.cuts[e][1]))
        self.edges_at.append(sorted(seen, key=repr))
        return k

    def is_open(self, state, i):
        return not state & self.across[i]

    def open_turns(self, state):
        return [i for i in range(self.p.m) if not state & self.across[i]]

    def number(self, r):
        """Motions are looked up by number. Comparing matrices of fractions is slow."""
        n = self.motion_no.get(r)
        if n is None:
            n = self.motion_no[r] = len(self.motion)
            self.motion.append(r)
            self.turned.append({})
        return n

    def turn_place(self, k, r):
        return self._turn_place(k, self.number(r))

    def _turn_place(self, k, n):
        t = self.turned[n].get(k)
        if t is None:
            q, g = self.where[k]
            t = self.turned[n][k] = self.place(q, mul(self.motion[n], g))
        return t

    def turn_mask(self, mask, r):
        return self._turn_mask(mask, self.number(r))

    def _turn_mask(self, mask, n):
        out, table = 0, self.turned[n]
        while mask:
            low = mask & -mask
            k = low.bit_length() - 1
            t = table.get(k)
            out |= 1 << (self._turn_place(k, n) if t is None else t)
            mask ^= low
        return out

    def _tries(self, i, k):
        """Motions of turn i that carry an edge of the piece at place k onto a cut that crosses C_i."""
        got = self.tries[i].get(k)
        if got is not None:
            return got
        sp, cuts = self.p.sp, self.p.cuts
        ai = cuts[i][0]
        cand = set()
        for (b, d) in self.edges_at[k]:
            for bb, dd in ((b, d), (neg(b), -d)):
                h, size = sp.dot(ai, bb), sp.dot(bb, bb)
                for j in self.p.cross_list[i]:
                    aj, dj = cuts[j]
                    if dd == dj and h == sp.dot(ai, aj) and size == sp.dot(aj, aj):
                        cand.add(self.number(sp.turn(ai, bb, aj)))
        got = self.tries[i][k] = tuple(sorted(cand))
        return got

    def match_list(self, i, content):
        """[(motion number, turned contents, turns j whose circle they now leave free)] for turn i."""
        got = self.match_cache[i].get(content)
        if got is not None:
            return got
        cand = set()
        for k in bits(content):
            cand.update(self._tries(i, k))
        got = []
        for n in sorted(cand):
            new = self._turn_mask(content, n)
            free = [j for j in self.p.cross_list[i] if not new & self.across[j]]
            if free:
                got.append((n, new, free))
        self.match_cache[i][content] = got
        return got

    def matches(self, i, content):
        """The same as {motion: (turned contents, turns left free)}."""
        return {self.motion[n]: (new, free) for n, new, free in self.match_list(i, content)}

    def angles_used(self):
        """Every match angle met so far, in degrees, for each turn."""
        return [sorted({round(self.angle(i, self.motion[n]), 2) for got in self.match_cache[i].values()
                        for n, _, _ in got}) for i in range(self.p.m)]

    def moves(self, state):
        """[(i, motion, new state)] for every open turn and every match that changes the state."""
        out = []
        for i in range(self.p.m):
            if state & self.across[i]:
                continue
            content = state & self.inside[i]
            rest = state ^ content
            if self.stops == 'home':
                out += [(i, r, rest | new) for r, new in self._home_moves(i, content)]
                continue
            for n, new, free in self.match_list(i, content):
                if new != content:
                    out.append((i, self.motion[n], rest | new))
        return out

    def play(self, word, state=None):
        """State after a play given as (turn, degrees). The angle must be a match, to a hundredth of a degree."""
        s = self.start if state is None else state
        for i, t in word:
            hit = [new for j, r, new in self.moves(s) if j == i and abs(self.angle(i, r) - t) < 0.01]
            if len(hit) != 1:
                raise ValueError(f'turn {i} cannot go by {t} degrees to another shape here')
            s = hit[0]
        return s

    def is_cross_stop(self, state):
        """Is this shape a branch: two open turns that cross?"""
        o = self.open_turns(state)
        return any(self.p.crossing[i][j] for i, j in itertools.combinations(o, 2))

    def angle(self, i, r):
        """Angle in degrees of motion r about axis i (for print only), from 0 up to 360."""
        sp = self.p.sp
        a = self.p.cuts[i][0]
        c = (sum(r[k][k] for k in range(3)) - 1) / 2
        t = degrees(acos(max(-1.0, min(1.0, float(c)))))
        e = next(x for x in sp.one if sgn(sp.dot(sp.normal(a, x), sp.normal(a, x))))
        s = sgn(sp.dot(act(r, e), sp.normal(a, e)))
        return t if s >= 0 else 360 - t

    def cosine(self, r):
        return (sum(r[k][k] for k in range(3)) - 1) / 2


def inverse(sp, g):
    """Inverse of a rotation for the table of dot products: G^-1 g^T G, found by solving with cofactors."""
    a = g
    c = [[a[(i + 1) % 3][(j + 1) % 3] * a[(i + 2) % 3][(j + 2) % 3]
          - a[(i + 1) % 3][(j + 2) % 3] * a[(i + 2) % 3][(j + 1) % 3] for j in range(3)] for i in range(3)]
    det = sum(a[0][j] * c[0][j] for j in range(3))
    return tuple(tuple(c[j][i] / det for j in range(3)) for i in range(3))


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


# ---------------------------------------------------------------- search

class Graph:
    def __init__(self, ex, depth, back, complete):
        self.ex, self.depth, self.back, self.complete = ex, depth, back, complete

    @property
    def states(self):
        return self.depth.keys()

    def path(self, goal):
        """Shortest list of (turn, motion, state after it) from the start."""
        out = []
        s = goal
        while self.back[s] is not None:
            prev, i, r = self.back[s]
            out.append((i, r, s))
            s = prev
        return out[::-1]


def explore(puzzle, labels=False, stops='match', limit=10 ** 7, start=None, goal=None, keep_back=True, allow=None, quiet=True):
    """Breadth-first search over all shapes at matches. allow(ex, state) -> bool can forbid stops (for
    instance to see what whole turns alone reach). goal(ex, state) -> bool ends the search early.
    stops='match' makes the complete list for a ball. stops='home' uses the fixed stops of the start."""
    ex = puzzle if isinstance(puzzle, Explorer) else Explorer(puzzle, labels, stops)
    s0 = ex.start if start is None else start
    depth = {s0: 0}
    back = {s0: None}
    layer = [s0]
    d = 0
    complete = True
    t0 = time.time()
    found = s0 if goal and goal(ex, s0) else None
    while layer and found is None:
        d += 1
        nxt = []
        for s in layer:
            for i, r, t in ex.moves(s):
                if t in depth or (allow and not allow(ex, t)):
                    continue
                depth[t] = d
                if keep_back:
                    back[t] = (s, i, r)
                nxt.append(t)
                if goal and goal(ex, t):
                    found = t
                    break
            if found is not None:
                break
        if len(depth) > limit:
            complete = False
            break
        layer = nxt
        if not quiet:
            print(d, len(nxt), len(depth), len(ex.where), round(time.time() - t0, 1), flush=True)
    g = Graph(ex, depth, back, complete and found is None)
    g.found = found
    return g


def trim(graph):
    """For a graph made with stops='home'. Returns (blocks, listed, branches).
    blocks[i]  turns that pieces in cap i can block, at the ball or where they stick out.
    listed     the shapes in which every open turn leaves the cut of some turn in blocks free.
    branches   those of them with two open turns that can block each other."""
    ex = graph.ex
    m = ex.p.m
    blocks = [[j for j in range(m) if j != i and ex.inside[i] & ex.across[j]] for i in range(m)]
    memo = {}

    def useful(s):
        for i in range(m):
            if s & ex.across[i]:
                continue
            c = s & ex.inside[i]
            v = memo.get((i, c))
            if v is None:
                v = memo[(i, c)] = any(not c & ex.across[j] for j in blocks[i])
            if not v:
                return False
        return True
    listed = {s for s in graph.depth if useful(s)}
    branches = {s for s in listed if any(j in blocks[i] or i in blocks[j]
                                         for i, j in itertools.combinations(ex.open_turns(s), 2))}
    return blocks, listed, branches


def missed_gaps(graph):
    """Do the fixed stops of a Solid miss an angle at which pieces that stick out leave a far cut free?
    For every filling of every cap met in the search and every cut that only such pieces can reach, the free
    angles are closed arcs, maybe single points. Returns (number of free arcs, those without a fixed stop).
    The ends of the arcs are computed with floats and a margin of 1e-9, so this is a numeric check."""
    ex = graph.ex
    p, sp = ex.p, ex.p.sp
    two = 2 * pi
    wide = Space(sp.g, max(sp.dot(q, q) for v in p.cells for q in p.corners[v]))
    far = [[j for j in range(p.m) if j != i and not p.crossing[i][j]
            and wide.meet(p.cuts[i], p.cuts[j])[0] == 2] for i in range(p.m)]
    memo = {}

    def past(k, i, j):
        """Open arcs of angles of turn i at which some corner of the piece at place k is beyond cut j."""
        if (k, i, j) not in memo:
            q, m = ex.where[k]
            a, (b, d) = p.cuts[i][0], p.cuts[j]
            out = memo[(k, i, j)] = []
            for x in {act(m, v) for cell in p.pieces[q] for v in p.corners[p.cells[cell]]}:
                t = sp.dot(a, x) / sp.dot(a, a)
                u = tuple(y - t * z for y, z in zip(x, a))
                low = float(t * sp.dot(a, b) - d)
                uu = sp.dot(u, u)
                if sgn(uu) == 0:
                    if low > 0:
                        out.append((0.0, two))
                    continue
                w = sp.normal(a, u)
                e, f = float(sp.dot(b, u)), float(sp.dot(b, w)) * sqrt(float(uu) / float(sp.dot(w, w)))
                r = hypot(e, f)
                if low - r > 1e-12:
                    out.append((0.0, two))
                elif low + r > 1e-12:
                    h = acos(max(-1.0, min(1.0, -low / r)))
                    out.append(((atan2(f, e) - h) % two, 2 * h))
        return memo[(k, i, j)]

    def free(arcs):
        if not arcs:
            return [(0.0, two)]
        if any(w >= two for _, w in arcs):
            return []
        arcs = sorted(arcs)
        out, end = [], arcs[0][0] + arcs[0][1]
        for s, w in arcs[1:] + [(arcs[0][0] + two, 0)]:
            if s > end - 1e-9:
                out.append((end % two, max(0.0, s - end)))
            end = max(end, s + w)
        return [(s, w) for s, w in out if not any(1e-9 < (s - x) % two < y - 1e-9 for x, y in arcs)]

    total, bad = 0, []
    for i, c in ex.home_cache:
        mask, at, stops = ex.dial[i]
        back = inverse(sp, at[(c & mask).bit_length() - 1])
        angles = [radians(ex.angle(i, mul(r, back))) for r in stops]
        for js in [[j] for j in far[i]] + ([far[i]] if len(far[i]) > 1 else []):
            for s, w in free([x for k in bits(c) for j in js for x in past(k, i, j)]):
                total += 1
                if not any((t - s + 1e-9) % two <= w + 2e-9 for t in angles):
                    bad.append((i, c, js, degrees(s), degrees(w)))
    return total, bad


def symmetries(puzzle):
    """All rotations and mirror images that carry the set of turns to itself, as matrices, with their sign."""
    sp, cuts = puzzle.sp, puzzle.cuts
    base = next(t for t in itertools.combinations(range(len(cuts)), 3)
                if sgn(sp.dot(sp.normal(cuts[t[0]][0], cuts[t[1]][0]), cuts[t[2]][0])))
    b = [cuts[k] for k in base]
    col = tuple(tuple(b[j][0][i] for j in range(3)) for i in range(3))
    back = inverse(sp, col)
    turns = set(cuts[:puzzle.m])
    others = set(cuts[puzzle.m:])
    out = []
    gram = [[sp.dot(x[0], y[0]) for y in b] for x in b]
    for im in itertools.permutations(cuts, 3):
        if any(x[1] != y[1] for x, y in zip(im, b)):
            continue
        if any(sp.dot(im[i][0], im[j][0]) != gram[i][j] for i in range(3) for j in range(3)):
            continue
        g = mul(tuple(tuple(im[j][0][i] for j in range(3)) for i in range(3)), back)
        if {(act(g, a), d) for a, d in turns} == turns and {(act(g, a), d) for a, d in others} == others:
            det = sum(g[0][j] * (g[1][(j + 1) % 3] * g[2][(j + 2) % 3] - g[1][(j + 2) % 3] * g[2][(j + 1) % 3])
                      for j in range(3))
            out.append((g, sgn(det)))
    return out


def count_up_to_symmetry(graph, states=None):
    """(shapes up to rotations and mirrors, shapes up to rotations, {symmetries kept: shapes})."""
    ex = graph.ex
    group = symmetries(ex.p)
    solid = isinstance(ex.p, Solid)
    maps = []
    for g, s in group:
        t = {}
        for name, k in ex.key.items():
            im = frozenset(frozenset(act(g, x) if solid else (act(g, x[0]), x[1]) for x in cell) for cell in name)
            t[k] = ex.key.get(im)
        maps.append((t, s))
    todo = set(graph.depth if states is None else states)
    full = rot = 0
    kept = {}
    while todo:
        s = next(iter(todo))
        b = list(bits(s))
        orb, orb_rot, same = set(), set(), 0
        for t, sign in maps:
            im = 0
            for k in b:
                im |= 1 << t[k]
            orb.add(im)
            if sign > 0:
                orb_rot.add(im)
            same += im == s
        if not orb <= todo:
            raise ValueError('the set of states is not symmetric')
        todo -= orb
        full += 1
        rot += len(orb) // len(orb_rot)
        kept[same] = kept.get(same, 0) + 1
    return full, rot, kept


# ---------------------------------------------------------------- examples

EDGES = ['UR', 'DR', 'UL', 'DL', 'FR', 'BR', 'FL', 'BL', 'UF', 'UB', 'DF', 'DB']     # turns of the Helicopter Cube


def helicopter():
    """The cuts of the Helicopter Cube on a ball: 12 turns about the middles of the edges, caps of 45 degrees.
    This ball puzzle is much freer than the cube itself. Its list has more than five million shapes."""
    axes = [(s, t, 0) for s in (1, -1) for t in (1, -1)]
    axes += [(s, 0, t) for s in (1, -1) for t in (1, -1)]
    axes += [(0, s, t) for s in (1, -1) for t in (1, -1)]
    return Puzzle(axes, 1, title='Helicopter cuts on a ball', names=EDGES)


def jumble_prism():
    """Jumble Prism: six turns. Basis lengths 1, sqrt 3, sqrt 3 make every number a fraction."""
    axes = [(2, 0, 1), (-1, 1, 1), (-1, -1, 1), (2, 0, -1), (-1, 1, -1), (-1, -1, -1)]
    # cap radius between 49.1 and 67.8 degrees: cos^2 = d^2 / (7 rr). d = 1, rr = 4/7 gives 60 degrees.
    return Puzzle(axes, 1, gram=((1, 0, 0), (0, 3, 0), (0, 0, 3)), rr=F(4, 7), title='Jumble Prism cuts on a ball')


def jumble_prism_solid():
    """The Jumble Prism as made: a prism with square sides, flat cuts, turns about its six corners."""
    b = jumble_prism()
    h = F(1, 2)
    body = [((-1, 0, 0), 1), ((h, h, 0), 1), ((h, -h, 0), 1), ((0, 0, 1), 3), ((0, 0, -1), 3)]
    return Solid([a for a, _ in b.cuts], 1, body, gram=((1, 0, 0), (0, 3, 0), (0, 0, 3)), rr=1,
                 title='Jumble Prism')


def cube_333():
    """The 3x3x3: six faces. Only the face turns move."""
    return Puzzle([(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)], F(1, 2), title='3x3x3')


def cube_222():
    """The 2x2x2 as three turns about half the ball. The corner that no turn moves keeps the cube still."""
    return Puzzle([(1, 0, 0), (0, 1, 0), (0, 0, 1)], 0, title='2x2x2')


def skewb():
    return Puzzle([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)], 0, title='Skewb')


def pyraminx():
    """Four axes of a tetrahedron, two cuts for each: the tip and the layer below it would share an axis, so
    the tips are left out. They turn by themselves and change nothing else."""
    return Puzzle([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)], F(7, 10), title='Pyraminx without tips')


def equal_turns(h, d, n=3):
    """n = 2 or 3 turns whose axes all make the angle with cosine h, caps a . x > d on the unit sphere."""
    h = F(h)
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)][:n]
    return Puzzle(axes, F(d), gram=((1, h, h), (h, 1, h), (h, h, 1)), title=f'{n} equal turns, cosine {h}, depth {d}')


CUBE = [((1, 0, 0), 1), ((-1, 0, 0), 1), ((0, 1, 0), 1), ((0, -1, 0), 1), ((0, 0, 1), 1), ((0, 0, -1), 1)]


def helicopter_solid(hidden=True):
    """The Helicopter Cube as made: a cube with flat cuts. hidden=True keeps the 12 inner pieces under the
    edges and the core."""
    b = helicopter()
    return Solid([a for a, _ in b.cuts], 1, CUBE, title='Helicopter Cube', names=EDGES,
                 keep=None if hidden else (lambda caps: len(caps) > 1))


def table():
    print('pieces | turns to the farthest shape | shapes | up to rotations | up to mirrors too | branches')
    def line(name, g, states, branches):
        up, rot, _ = count_up_to_symmetry(g, states)
        print(f'{name}: {len(g.ex.p.cells)} | {max(g.depth[s] for s in states)} | {len(states)} | {rot} | {up} | '
              f'{len(branches)}', flush=True)
    for p in (cube_222(), cube_333(), skewb(), pyraminx(), equal_turns(F(1, 2), F(82, 100)),
              equal_turns(F(1, 2), F(1, 2)), jumble_prism()):
        g = explore(p, keep_back=False)
        line(p.title, g, g.depth, [s for s in g.depth if g.ex.is_cross_stop(s)])
        print('   angles of turn 0:', g.ex.angles_used()[0])
    for p in (jumble_prism_solid(), helicopter_solid()):
        g = explore(p, stops='home', keep_back=False)
        _, listed, branches = trim(g)
        two = [s for s in g.depth if len(g.ex.open_turns(s)) > 1]
        line(p.title + ', all fixed stops', g, g.depth, two)
        line(p.title + ', only useful stops', g, listed, branches)
        print('   free arcs of far cuts, those without a fixed stop:', missed_gaps(g)[0], len(missed_gaps(g)[1]))


if __name__ == '__main__':
    table()
