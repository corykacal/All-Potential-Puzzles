"""A translating six-tip piece with exactly the center space of solid_surface."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, product

if __package__:
    from .test_solid_surface import Solid
else:
    from test_solid_surface import Solid


AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def add(p, q):
    return tuple(x+y for x, y in zip(p, q))


def mul(a, p):
    return tuple(a*x for x in p)


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def cross(p, q):
    return tuple(p[i-2]*q[i-1]-p[i-1]*q[i-2] for i in range(3))


def planes(cell):
    """Return inequalities normal . position <= rhs from the affine slacks."""
    rhs = cell.slacks((0, 0, 0))
    values = [cell.slacks(q) for q in AXES]
    return tuple((tuple(b-a for a in row), b) for row, b in zip(zip(*values), rhs))


def vertices(cell):
    constraints = planes(cell)
    corners = set()
    for (a, x), (b, y), (c, z) in combinations(constraints, 3):
        det = dot(a, cross(b, c))
        if det:
            num = add(add(mul(x, cross(b, c)), mul(y, cross(c, a))), mul(z, cross(a, b)))
            point = mul(F(1, det), num)
            if min(cell.slacks(point)) >= 0:
                corners.add(point)
    return tuple(sorted(corners))


def stretch(model):
    return max(model.n+1, model.peak+2)


def tips(model, radius=1):
    if not isinstance(radius, (int, F)) or radius <= 0:
        raise ValueError('Use a positive rational radius')
    return tuple(mul(sign*radius*length, v) for length, v in zip((stretch(model), 1, 1), AXES)
                 for sign in (-1, 1))


def housing(model, radius=1):
    """One convex hull per cell, in the original coordinates. Redundant vertices allowed."""
    piece = tips(model, radius)
    for cell in model.cells():
        yield tuple(sorted({add(a, b) for a, b in product(vertices(cell), piece)}))


def ordinary(model, point):
    """Map the one-slot version to three axis meters for the piece and housing."""
    if len(model.groups) != 1:
        raise ValueError('Use one slot for the three ordinary axis meters')
    x, y, z = point
    return x, y, x-3*z


def support_tests(cell, model, radius=1):
    """Candidate supporting planes for the expanded cell, for independent checks.

    A facet is supported by a face of one summand or a pair of nonparallel
    edges. Overgenerate directions using all plane pairs and tip pairs.
    """
    piece = tips(model, radius)
    a = stretch(model)
    return expanded_facets(cell, piece, product((-1, 1), (-a, a), (-a, a)))


def expanded_facets(cell, piece, facet_normals):
    """Supporting inequalities for one cell expanded by a convex polytope."""
    points = vertices(cell)
    normals = {v for v, _ in planes(cell)}
    normals.update(facet_normals)
    edges = {cross(u, v) for (u, _), (v, _) in combinations(planes(cell), 2)}
    for edge in edges:
        for p, q in combinations(piece, 2):
            v = cross(edge, add(p, mul(-1, q)))
            if any(v):
                first = next(abs(c) for c in v if c)
                v = mul(F(1, first), v)
                normals.update((v, mul(-1, v)))
    # Keep actual facet directions. The Cartesian sum of the two exposed
    # faces spans a plane exactly when it has two independent directions.
    for v in normals:
        faces = []
        heights = []
        for shape in (points, piece):
            high = max(dot(v, p) for p in shape)
            face = [p for p in shape if dot(v, p) == high]
            heights.append(high)
            faces.extend(add(p, mul(-1, face[0])) for p in face[1:])
        if faces and any(any(cross(faces[0], d)) for d in faces[1:]):
            yield v, sum(heights)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--stages', type=int, default=5)
    args = parser.parse_args()
    if args.stages < 2:
        parser.error('Use at least two stages for the sphere')
    n = args.stages
    model = Solid(n, (tuple(range(n)),))
    print('axis-meter piece vertices', [ordinary(model, p) for p in tips(model)])
    print('housing pieces', sum(1 for _ in housing(model)))
    print('start', ordinary(model, (0, 0, 0)),
          'finish', ordinary(model, (n*model.width, 0, n*model.height)))
    print('sphere dimension', n-2, 'limits', model.limits([n-1]))
    print('filled simplex limits', model.limits([n]))
