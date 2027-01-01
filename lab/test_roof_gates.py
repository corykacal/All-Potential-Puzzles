"""Independent clipping and cost checks for the serial post construction."""
import unittest
from fractions import Fraction as F
from itertools import pairwise, product
from math import comb

if __package__:
    from .roof_gates import Rooms, variation
else:
    from roof_gates import Rooms, variation


def clip(p, q, cell):
    lo, hi = cell
    left, right = 0, 1
    for a, b, x, y in zip(p, q, lo, hi, strict=True):
        if a == b:
            if not x <= a <= y:
                return None
        else:
            u, v = sorted((F(x-a, b-a), F(y-a, b-a)))
            left, right = max(left, u), min(right, v)
    return (left, right) if left <= right else None


def fits(p, q, cells):
    end = 0
    for a, b in sorted(section for c in cells if (section := clip(p, q, c))):
        if a > end:
            break
        end = max(b, end)
    return end == 1


class RoofGates(unittest.TestCase):
    def test_entire_sampled_cube(self):
        # Reuse intervals common to many switches, but check every distinct segment.
        for prices in ((1, 1, 1), (2, 1, 4)):
            rooms = Rooms(prices)
            cells = list(rooms.boxes())
            self.assertEqual(len(cells), 23)
            seen = set()
            for ticks in product(range(9), repeat=3):
                points = rooms.path([F(t, 8) for t in ticks])
                for p, q in pairwise(points):
                    if (p, q) not in seen:
                        seen.add((p, q))
                        self.assertTrue(fits(p, q, cells))
                expected = sum(h*[0, 1, 2, 2, 2, 2, 2, 1, 0][t] for h, t in zip(prices, ticks))
                self.assertEqual(variation(points), rooms.baseline+expected)
                if any(t in (0, 8) for t in ticks) and prices == (1, 1, 1):
                    self.assertLessEqual(variation(points), 364)

    def test_forbidden_crossing(self):
        rooms = Rooms((1, 1, 1))
        p = rooms.path([F(1, 2)]*3)
        self.assertEqual(variation(p), 366)
        cells = list(rooms.boxes())
        self.assertFalse(fits((-3, 0, F(99, 100)), (3, 0, F(99, 100)), cells))
        self.assertTrue(fits((-3, 0, 1), (3, 0, 1), cells))
        self.assertFalse(fits((-3, 0, -1), (3, 0, -1), cells))
        self.assertFalse(fits((3, 0, -59), (7, 0, -59), cells))
        self.assertTrue(fits((3, 0, -60), (7, 0, -60), cells))
        expanded = list(rooms.boxes(housing=True))
        for (a, b), (x, y) in zip(cells, expanded, strict=True):
            self.assertEqual({u-v for u, v in zip(a, x)}, {F(1, 8)})
            self.assertEqual({u-v for u, v in zip(y, b)}, {F(1, 8)})
        self.assertFalse(fits((0, 0, 0), (0, 0, 0), expanded))

    def test_unit_grid(self):
        for n in range(1, 8):
            rooms = Rooms((1,)*n)
            self.assertFalse(list(rooms.faces(rooms.baseline-1)))
            for k in range(n+1):
                fs = list(rooms.faces(rooms.baseline+2*k+1))
                self.assertEqual(len(fs), sum(comb(n, j) for j in range(k+1)))
                for signs in product((0, 1), repeat=n):
                    path = rooms.path([F(a, 2) for a in signs])
                    cube = tuple(i for i, a in enumerate(signs) if a)
                    self.assertEqual(cube in fs, variation(path) <= rooms.baseline+2*k+1)

    def test_cost_wall(self):
        model = Rooms((1, 2, 4))
        for k in range(8):
            self.assertEqual(len(list(model.faces(model.baseline+2*k))), k+1)
        for prices in ((), (0,), (1, -1), (F(1, 2),)):
            with self.assertRaises(ValueError):
                Rooms(prices)
        with self.assertRaises(ValueError):
            list(model.faces(model.baseline+17))
        with self.assertRaises(ValueError):
            model.path([0, 0, F(4, 3)])


if __name__ == '__main__':
    unittest.main()
