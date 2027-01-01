"""Finite checks for the rate estimates and periodic replay."""
from fractions import Fraction as F
import unittest

if __package__:
    from .route_rates import Gate, close, cyclic, defect, discrepancy, reduced, samples
else:
    from route_rates import Gate, close, cyclic, defect, discrepancy, reduced, samples


class RateTests(unittest.TestCase):
    def test_triangle(self):
        a, b = (Gate([[(i,)] for i in order], [(1,)], [1])
                for order in [(1, 2, 3), (1, 3, 2)])
        self.assertEqual({v for _, v in samples((a, b), 2)}, {(2, 3), (3, 2), (2, 2)})
        out = discrepancy(a, b, 3)
        self.assertEqual((out['limsup'][0], out['all'][0]), (1, 2))

    def test_two_labels(self):
        a = Gate([[(1,), (2,)], [(5,), (7,)]], [(2,)], [3])
        b = Gate([[(2,), (3,)], [(6,), (8,)]], [(2,)], [3])
        for n in range(1, 6):
            for w in reduced(2, n):
                self.assertEqual(cyclic(a, close(w, 2))[0], 9)
                self.assertEqual(cyclic(b, close(w, 2))[0], 9)
                self.assertEqual(b.solve(w)['costs'][0] - a.solve(w)['costs'][0], 4)

    def test_defect(self):
        g = Gate([[(1, 0)], [(2, 0), (0, 2)], [(0, 1)]], [(1, 2)], [F(1, 3)])
        c = defect(g)
        self.assertEqual(c, 8)

        def price(w):
            return g.solve(w)['costs'][0] - 2*g.rail[0]

        for n in range(1, 4):
            for w in reduced(3, n):
                lap = close(w, 3)
                value = cyclic(g, lap)[0]
                self.assertLessEqual(abs(price(w) - n*value), 2*c)
                self.assertEqual(cyclic(g, lap[::-1])[0], value)
                for i in range(1, n):
                    self.assertTrue(0 <= price(w[:i]) + price(w[i:]) - price(w) <= c)
        for w in [(1, 2, 3), (1, 2)]:
            rate = cyclic(g, w)[0]
            for t in range(1, 4):
                self.assertTrue(0 <= price(w*t) - rate*len(w)*t <= c)

    def test_reject(self):
        g = Gate([[(1,)], [(2,)]], [(1,)], [1])
        for w in [(), (1,), (1, 2, 1), (1, 1, 2), (1, 3)]:
            with self.assertRaises(ValueError):
                cyclic(g, w)
        with self.assertRaises(ValueError):
            list(samples([g], 0))
        with self.assertRaises(ValueError):
            cyclic(Gate(g.windows, [(1,), (1,)], [1, 1]), (1, 2))


if __name__ == "__main__":
    unittest.main()
