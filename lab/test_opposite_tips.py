"""Independent center and opposite-corner fits in the universal solid."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .probe_tips import Solid, add, dot, expanded_facets, mul, stretch, vertices
else:
    from probe_tips import Solid, add, dot, expanded_facets, mul, stretch, vertices


def frame(model):
    a = stretch(model)
    return ((1, -a, -a), (0, 1, -1), (0, 0, 1))


def corner(model, signs):
    u, v, w = signs
    return u+stretch(model)*(v+2*w), v+w, w


def carrier(model, scale):
    if scale <= 0:
        raise ValueError('Use a positive scale')
    return [corner(model, signs) for signs in product((-scale, scale), repeat=3)]


def housing(model, scale):
    piece = carrier(model, scale)
    for cell in model.cells():
        yield tuple(add(p, q) for p, q in product(vertices(cell), piece))


class TwoTips(unittest.TestCase):
    def test_frame(self):
        for n in (1, 5, 7):
            model = Solid(n, (tuple(range(n)),))
            for signs in product((-1, 1), repeat=3):
                self.assertEqual(tuple(dot(v, corner(model, signs)) for v in frame(model)), signs)

    def test_both_corners(self):
        model = Solid(2, ((0, 1),))
        piece = carrier(model, F(1, 4))
        normals = [mul(sign, v) for v in frame(model) for sign in (-1, 1)]
        cells = list(model.cells())
        hulls = [tuple(expanded_facets(c, piece, normals)) for c in cells]
        for rows, points in zip(hulls, housing(model, F(1, 4)), strict=True):
            self.assertGreaterEqual(len(rows), 4)
            for v, b in rows:
                self.assertEqual(max(dot(v, p) for p in points), b)

        def fits(q):
            return any(all(dot(v, q) <= b for v, b in rows) for rows in hulls)

        lo, hi = piece[0], piece[-1]
        start = (0, 0, 0)
        finish = (2*model.width, 0, 2*model.height)
        self.assertTrue(fits(add(start, lo)))
        self.assertFalse(fits(add(start, mul(3, lo))))
        self.assertTrue(fits(add(finish, hi)))
        self.assertFalse(fits(add(finish, mul(3, hi))))
        for point in model.canonical([F(1, 4), F(3, 4)])+[c.interior() for c in cells]:
            for delta in [start]+carrier(model, F(1, 32)):
                q = add(point, delta)
                direct = any(min(c.slacks(q)) >= 0 for c in cells)
                self.assertEqual(fits(add(q, hi)) and fits(add(q, lo)), direct, q)

    def test_necessary_condition(self):
        # A missing midpoint between comparable sites defeats the corner test.
        sites = [(0, 0, 0), (2, 2, 2)]
        mid = (1, 1, 1)
        for direction in (-1, 1):
            tip = add(mid, (direction,)*3)
            self.assertTrue(any(max(abs(x-y) for x, y in zip(tip, p)) <= 1 for p in sites))
        self.assertNotIn(mid, sites)


if __name__ == '__main__':
    unittest.main()
