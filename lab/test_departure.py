"""Exact tests of the strip fold and its path lifts in departure.md."""
from fractions import Fraction as F
from itertools import product
import unittest


def fold(u, d):
    return u + (2*u - 1)*abs(d), d*u*(1-u)


def reports(point, u):
    """Test a proposed reading by the scalar equation on the plane."""
    x, y = point
    if not y:
        return u == max(0, min(1, x))
    return 0 < u < 1 and (x-u)*u*(1-u) == abs(y)*(2*u-1)


def hidden(point, u, sign=1):
    x, y = point
    if u in (0, 1):
        return sign*abs(x-u)
    return y/(u*(1-u))


class Departure(unittest.TestCase):
    def test_inversion(self):
        values = [F(i, 12) for i in range(13)]
        for u, k in product(values, range(-20, 21)):
            point = fold(u, F(k, 3))
            self.assertEqual([v for v in values if reports(point, v)], [u])
            for sign in (-1, 1):
                self.assertEqual(fold(u, hidden(point, u, sign)), point)
            self.assertGreaterEqual(sum(map(abs, point)), abs(F(k, 3))/4-1)

    def test_interpolation_with_turns(self):
        for a, b, i, j in product((F(0), F(1, 3), F(1)), repeat=4):
            start, finish = fold(a, 5*i-2), fold(b, 3*j-1)
            d0, d1 = hidden(start, a, -1), hidden(finish, b)
            visible = [a, F(1, 4), F(0), F(0), F(1), F(1, 2), b]
            path = []
            for n, u in enumerate(visible):
                s = F(n, len(visible)-1)
                point = fold(u, (1-s)*d0+s*d1)
                self.assertTrue(reports(point, u))
                path.append(point)
            self.assertEqual((path[0], path[-1]), (start, finish))

    def test_endpoint_fold(self):
        for k in range(17):
            t = F(k, 16)
            p, q = (fold(t/2, sign*(1-t)) for sign in (-1, 1))
            self.assertTrue(reports(p, t/2) and reports(q, t/2))
            self.assertEqual(p[0], q[0])
            self.assertEqual(p[1], -q[1])
            self.assertEqual(p == q, k in (0, 16))
            for u in (F(0), F(1)):
                self.assertEqual(fold(u, 2*(1-t)), fold(u, -2*(1-t)))


if __name__ == "__main__":
    unittest.main()
