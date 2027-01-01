"""Cross-check signed openings against continuous optimization and finite runs."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import unittest

if __package__:
    from .convex_words import Gate
    from .signed_gates import Machine, signed_grid, trials, distinguish
    from .test_box_readings import words
else:
    from convex_words import Gate
    from signed_gates import Machine, signed_grid, trials, distinguish
    from test_box_readings import words


def equality(v, rhs):
    return [(v, rhs), (tuple(-x for x in v), -rhs)]


def offset():
    return signed_grid([1, 1, 2], [
        equality((1, 1, 0), 1)+equality((-1, 0, 1), 0),
        equality((1, -1, 0), 0)+equality((-1, 0, 1), 1)])


class SignedTests(unittest.TestCase):
    def test_legal_mesh(self):
        self.assertEqual(signed_grid([1], [[((1,), Q(1, 3))]])[0],
                         [(0,), (Q(1, 6),), (Q(1, 3),)])
        for rows in ([[((2,), 1)]], [[((1,), -1)]], [[((1,), 1)], [((-1,), -1)]]):
            with self.assertRaises(ValueError):
                signed_grid([1], rows)
        with self.assertRaises(ValueError):
            Machine(offset(), [1, 0, 1], 1)

    def test_projection_vs_lp(self):
        points = offset()
        self.assertEqual(list(map(len, points)), [3, 3])
        endpoints = [w[::2] for w in points]
        for weights in ([1, 1, 1], [Q(5, 3), Q(2, 5), 1]):
            continuous = Gate(endpoints, [weights], [1])
            model = Machine(points, weights, 1)
            for n in (1, 3, 5, 7):
                for word in words(2, n):
                    exact = continuous.solve([1+i for i in word])['costs'][0]
                    self.assertEqual(model.price(word), exact)
        a, b = [Machine(samples, [1]*3, 1) for samples in (points, endpoints)]
        self.assertEqual((a.price((0, 1, 0)), b.price((0, 1, 0))), (10, 11))
        self.assertEqual(distinguish(a, b), (0, 1, 0))

    def test_exact_machine(self):
        rng = Random(73)
        for k in (1, 2, 3, 4):
            for _ in range(5):
                pts = [[(2*a+1, 0), (2*a+2, rng.randrange(4))] for a in range(k)]
                m = Machine(pts, (1, 2), 3)
                equivalent = Machine([[tuple(t*2 for t in p) for p in w] for w in pts],
                                     (Q(1, 2), 1), 3)
                self.assertIsNone(distinguish(m, equivalent))
                n, tests = trials(m, equivalent)
                self.assertEqual(len(tests), len(set(tests)))
                self.assertLessEqual(max(map(len, tests)), n-2*k+3 if k >= 2 else 1)
                for w in tests:
                    self.assertTrue(len(w) % 2 and all(i != j for i, j in zip(w, w[1:])))
                for w in words(k, 3 if k > 1 else 1):
                    best = min(sum(m.dist(x, y) for x, y in zip((m.origin,)+p, p+(m.origin,)))
                               for p in product(*(pts[i] for i in w)))
                    self.assertEqual(m.price(w), best+(len(w)+2)*3)

    def test_unrelated_layouts(self):
        unit = [[(int(a == 0), int(a == 1), int(a == 2))] for a in range(3)]
        shifted = [[(1, *w[0])] for w in unit]
        a = Machine(unit, [1]*3, 3)
        b = Machine(shifted, [2]*4, 1)
        self.assertIsNone(distinguish(a, b))
        self.assertIsNotNone(distinguish(a, Machine(shifted, [2]*4, 2)))
        self.assertNotEqual(a.price((0, 0, 0)), b.price((0, 0, 0)))


if __name__ == '__main__':
    unittest.main()
