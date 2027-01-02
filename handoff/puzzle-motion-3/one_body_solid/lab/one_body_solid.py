"""Contacts of one loose body whose space of free poses is the suspension of a circle with a disc glued on n times around.

For n = 2 this is the suspension of the projective plane, for n = 1 a point up to homotopy.  Coordinates of a pose near setup:
o = q + w x s is the displacement seen at station s.  X = (q1, q2), Y = (q1 + w2, q2 - w1), d = q3, and W = (X, w3).
Station (b1, b2, 0) sees X + w3 (-b2, b1) and d - b.Y, so a contact there can forbid a rod of direction (b2, -b1, 1) in the
space of W as long as Y lies in the cap max(|Y1|, |Y2|) < b.Y + c.  In the space of W we use the three rod directions as axes
g1, g2, g3.  A cell of the lattice is a triple of doubled coordinates, even = lattice point, odd = open unit interval.
"""
from collections import namedtuple
from fractions import Fraction as F
from itertools import product

Field = namedtuple("Field", "kind station ineqs escape")          # blocks when a.o > c for every (a, c) in ineqs
SLOPES = ((F(1, 2), F(0)), (F(-1, 2), F(0)), (F(0), F(-1, 2)))    # slope of the caps used by rods along g1, g2, g3
SMALL, LARGE = F(1, 4), F(3, 4)
# g1, g2, g3 as linear functions of (o1, o2); the function for an axis is readable with the two other slopes
READ = {(0, 1): (1, 1), (0, 2): (-2, 0), (1, 0): (1, -1), (1, 2): (-2, 0), (2, 0): (1, -1), (2, 1): (1, 1)}


def line(path, goal):
    """extend a lattice path straight to the goal"""
    p = list(path[-1])
    for axis in range(3):
        while p[axis] != goal[axis]:
            p[axis] += 1 if goal[axis] > p[axis] else -1
            path.append(tuple(p))


def coil(n):
    """closed lattice curve with n turns around the vertical line through (1/2, 1/2); every empty cell lies on an empty line"""
    ring, path, top = ((0, 0), (1, 0), (1, 1), (0, 1)), [(0, 0, 0)], 4 * n - 1
    for k in range(4 * n):
        line(path, ring[k % 4] + (k,))
        line(path, ring[(k + 1) % 4] + (k,))
    for q in ((0, -1, top), (-1, -1, top), (-1, -2, top), (-1, -2, 0), (-1, -1, 0), (0, -1, 0)):
        line(path, q)
    return path


def thicken(path):
    """unit cubes at the doubled places of the vertices and edges of the curve; a cube c fills [c, c + 1]"""
    cubes = set()
    for a, b in zip(path, path[1:] + path[:1]):
        cubes.add(tuple(2 * x for x in a))
        cubes.add(tuple(x + y for x, y in zip(a, b)))
    return cubes


def closure(cubes):
    return {c for q in cubes for c in product(*[(2 * x, 2 * x + 1, 2 * x + 2) for x in q])}


def faces(c):
    """proper faces of a cell"""
    return [f for f in product(*[(x,) if x % 2 == 0 else (x - 1, x, x + 1) for x in c]) if f != c]


def box(cubes):
    return tuple(min(q[i] for q in cubes) for i in range(3)), tuple(max(q[i] for q in cubes) + 1 for i in range(3))


def rods(cubes):
    """minimal free planar cells for each axis: (axis, other axes, cell); their open stars times the axis avoid the cubes"""
    solid, (lo, hi), out = closure(cubes), box(cubes), []
    for axis in range(3):
        i, j = [k for k in range(3) if k != axis]
        shadow = {(c[i], c[j]) for c in solid}
        free = {s for s in product(range(2 * lo[i], 2 * hi[i] + 1), range(2 * lo[j], 2 * hi[j] + 1)) if s not in shadow}
        out += [(axis, (i, j), s) for s in sorted(free) if not any(f in free for f in faces(s))]
    return out


def interval(x):
    """open star of a one-dimensional cell"""
    return (F(x - 1, 2), F(x + 1, 2)) if x % 2 else (F(x, 2) - 1, F(x, 2) + 1)


def rod_field(kind, axis, others, cell, c):
    """forbid W in the open rod and d - b.Y < c"""
    b1, b2 = SLOPES[axis]
    ineqs = [((b1, b2, F(-1)), -c)]
    for k, x in zip(others, cell):
        a, (low, high) = READ[axis, k], interval(x)
        ineqs += [((F(a[0]), F(a[1]), F(0)), low), ((F(-a[0]), F(-a[1]), F(0)), -high)]
    return Field(kind, (b1, b2, F(0)), ineqs, (0, 0, -1))


def build(cubes, tunnel=(1, 1)):
    """all contacts; the tunnel is the open unit square with corner `tunnel`, it runs along g3"""
    lo, hi = box(cubes)
    top, sides = (0, 0, 1), ((1, 0), (-1, 0), (0, 1), (0, -1))
    out = [Field("below", top, [((a, b, -1), 0)], (0, 0, -1)) for a, b in sides]
    out.append(Field("above", top, [((a, b, 1), 0) for a, b in sides], (0, 0, 1)))
    out.append(Field("lid", top, [((0, 0, 1), 1)], (0, 0, 1)))
    for k, axis in ((0, 2), (1, 2), (2, 0)):
        a, station = READ[axis, k], SLOPES[axis] + (F(0),)
        out.append(Field("box", station, [((-a[0], -a[1], 0), -lo[k])], (-a[0], -a[1], 0)))
        out.append(Field("box", station, [((a[0], a[1], 0), hi[k])], (a[0], a[1], 0)))
    out += [rod_field("rod", axis, others, cell, SMALL) for axis, others, cell in rods(cubes)]
    out.append(rod_field("tunnel", 2, (0, 1), (2 * tunnel[0] + 1, 2 * tunnel[1] + 1), LARGE))
    return out


def pose(Y, d, g):
    """translation and rotation vector of the pose with the given readings"""
    x1, x2, w3 = -F(g[2]) / 2, F(g[1] - g[0]) / 2, F(g[0] + g[1] + g[2])
    return (x1, x2, F(d)), (x2 - Y[1], Y[0] - x1, w3)


def blocked(field, q, w):
    s = field.station
    o = (q[0] + w[1] * s[2] - w[2] * s[1], q[1] + w[2] * s[0] - w[0] * s[2], q[2] + w[0] * s[1] - w[1] * s[0])
    return all(a[0] * o[0] + a[1] * o[1] + a[2] * o[2] > c for a, c in field.ineqs)
