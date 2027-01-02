"""Contacts of one loose body whose free poses are an exact copy of a given cubical set in four-space.

Input: a finite set of cells of the cubical lattice 2Z x 2Z x 2Z x 2Z, closed under taking faces.
A cell is a pair (s, t) of planar cells.  A planar cell is the tuple of doubled-free centre coordinates:
coordinate even means a lattice value, coordinate odd means the open interval of length two around it.
Output: a finite list of contact fields in the format of one_body.py.  A field is a station, strict
inequalities a.o > c for the displacement o = q + w x s seen there, and an escape vector.
"""
from collections import namedtuple
from fractions import Fraction as F
from itertools import product

Field = namedtuple("Field", "kind station ineqs escape")


def g(t):
    """piecewise linear interpolation of t*t at the integers"""
    k = t.numerator // t.denominator if isinstance(t, F) else int(t // 1)
    return (2 * k + 1) * t - k * (k + 1)


def lift(y):
    """convex height over the second plane; it is linear exactly on the barycentric triangles of the lattice"""
    u, v = F(y[0]), F(y[1])
    return g(u) + g(v) + 4 * g((u + v) / 2) + 4 * g((u - v) / 2)


def closure(cells):
    """add all faces"""
    def faces(c):
        return product(*[(x,) if x % 2 == 0 else (x - 1, x, x + 1) for x in c])
    return {f for c in cells for f in faces(c)}


def star(s):
    """open star of a planar cell, an open rectangle: inequalities in two variables"""
    out = []
    for i, x in enumerate(s):
        r = 1 if x % 2 else 2
        for sign in (1, -1):
            out.append((tuple(sign * (i == k) for k in (0, 1)), sign * x - r))
    return out


def plane_through(p, q, r):
    """(a, b, c) with a u + b v + c equal to the given values at three points ((u, v), value)"""
    (x1, y1), f1 = p
    (x2, y2), f2 = q
    (x3, y3), f3 = r
    D = (x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)
    a = F((f2 - f1) * (y3 - y1) - (f3 - f1) * (y2 - y1)) / D
    b = F((x2 - x1) * (f3 - f1) - (x3 - x1) * (f2 - f1)) / D
    return a, b, f1 - a * x1 - b * y1


def caps(t):
    """affine functions a with {lift < a} inside the open star of t and covering t"""
    u, v = t
    top = lift(t)
    if u % 2 == 0 and v % 2 == 0:
        a, b, _ = plane_through(((u + 1, v), lift((u + 1, v))), ((u - 1, v), lift((u - 1, v))),
                                ((u, v + 1), (lift((u, v + 1)) - lift((u, v - 1))) / 2 + lift((u + 1, v)) / 2
                                 + lift((u - 1, v)) / 2))
        return [(a, b, top + 1 - a * u - b * v)]
    if u % 2 and v % 2:
        out = []
        for m, k in (((u + e, v), (u + e, v + f)) for e in (1, -1) for f in (1, -1)):
            out.append(plane_through((m, lift(m)), (k, lift(k)), (t, top + 1)))
        for m, k in (((u, v + e), (u + f, v + e)) for e in (1, -1) for f in (1, -1)):
            out.append(plane_through((m, lift(m)), (k, lift(k)), (t, top + 1)))
        return out
    along = (1, 0) if u % 2 else (0, 1)
    p, q = (u - along[0], v - along[1]), (u + along[0], v + along[1])
    r = (u + along[1], v + along[0])
    return [plane_through((p, lift(p)), (q, lift(q)), (r, lift(r)))]


def build(cells):
    """all fields for the closed cell set; also the coupling number L of the tie wz = -L x2"""
    cells = closure(cells)
    lo = [min(c[i] for c in cells) // 2 * 2 for i in range(4)]
    hi = [-(-max(c[i] for c in cells) // 2) * 2 for i in range(4)]
    hi = [max(h, l + 2) for h, l in zip(hi, lo)]
    slope = 2 + 8 * (max(map(abs, lo + hi)) + 2)
    L = F(1, 2 * slope)
    zero, one = F(0), F(1)
    out = [Field("tie", (1 / L, zero, zero), [((zero, s * one, zero), zero)], (zero, s * one, zero)) for s in (1, -1)]
    for s, c in ((1, -lo[2]), (-1, hi[2])):
        out.append(Field("rim", (zero, zero, one), [((-s, 0, 0), c)], (-s, 0, 0)))
    for s, c in ((1, -lo[3]), (-1, hi[3])):
        out.append(Field("rim", (zero, zero, one), [((0, -s, 0), c)], (0, -s, 0)))
    for s, c in ((1, -lo[0]), (-1, hi[0])):
        out.append(Field("rim", (zero, zero, zero), [((-s, 0, 0), c)], (-s, 0, 0)))
    for s, c in ((1, -lo[1]), (-1, hi[1])):
        out.append(Field("rim", (zero, zero, zero), [((0, -s, 0), c)], (0, -s, 0)))
    facets = []
    for u in range(lo[2] + 1, hi[2], 2):
        for v in range(lo[3] + 1, hi[3], 2):
            for m, k in [((u + e, v), (u + e, v + f)) for e in (1, -1) for f in (1, -1)] + \
                        [((u, v + e), (u + f, v + e)) for e in (1, -1) for f in (1, -1)]:
                facets.append(plane_through((m, lift(m)), (k, lift(k)), ((u, v), lift((u, v)))))
    for a, b, c in facets:                      # below the surface
        out.append(Field("below", (zero, zero, one), [((a, b, -one), -c)], (zero, zero, -one)))
    out.append(Field("above", (zero, zero, one), [((-a, -b, one), c) for a, b, c in facets], (zero, zero, one)))
    planar = lambda i: list(product(range(lo[i], hi[i] + 1), range(lo[i + 1], hi[i + 1] + 1)))
    for s in planar(0):
        for t in planar(2):
            if s + t in cells:
                continue
            for a, b, c in caps(t):             # X in the star of s and d < a Y1 + b Y2 + c
                k = 1 - L * a                   # o = (x + L b y, k y, d + (a,b).X - (a,b).Y)
                ine = [((a, (b - a * L * b) / k, -one), -c)]
                for (m, n), r in star(s):
                    ine.append(((F(m), (n - m * L * b) / k, zero), F(r)))
                out.append(Field("cell", (a, b, zero), ine, (zero, zero, -one)))
    return out, L


def pose(X, Y, d, wz):
    """(x, y, d, wx, wy, wz) with X = (x, y) and Y = (x + wy, y - wx)"""
    return (X[0], X[1], d, X[1] - Y[1], Y[0] - X[0], wz)


def blocked(f, xi):
    x, y, d, p, q, r = xi
    s = f.station
    o = (x + q * s[2] - r * s[1], y + r * s[0] - p * s[2], d + p * s[1] - q * s[0])
    return all(a[0] * o[0] + a[1] * o[1] + a[2] * o[2] > c for a, c in f.ineqs)
