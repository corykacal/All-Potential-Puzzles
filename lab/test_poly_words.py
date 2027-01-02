"""Exact checks for the four rotated trapezoids in research/travel/poly_words.md."""
from fractions import Fraction as Q
from itertools import pairwise
import sys
import unittest

if __package__:
    from .convex_words import Gate
else:
    from convex_words import Gate


def point(i, u, v):
    return ((1+u, 1+v), (4-v, 1+u), (4-u, 4-v), (1+v, 4-u))[i % 4]


def windows(rho):
    corners = [(0, 0), (1, 0), (1, 1-rho), (0, 1)]
    return [[point(i, u, v) for u, v in corners] for i in range(4)]


def witness(r, rho):
    values = [Q(0)]
    for _ in range(4*r-2):
        values.append(1-rho*values[-1])
    poses = [(Q(0), Q(0)), *pairwise(values+[Q(0)]), (Q(0), Q(0))]
    return 16*r+7-2*sum(values), poses


def reference(n, rho):
    """Closed form from summing the geometric series."""
    m = 4*n-2
    total = Q(m)/(1+rho)+rho*(1-(-rho)**m)/(1+rho)**2
    return 16*n+7-2*total


class FourWindows(unittest.TestCase):
    def test_direct_travel(self):
        for rho in [Q(1, 2), Q(2, 3), Q(19, 20), Q(1)]:
            for n in (1, 2, 3, 7, 20, 50):
                price, poses = witness(n, rho)
                self.assertEqual(len(poses), 4*n+1)
                self.assertEqual(price, reference(n, rho))
                for u, v in poses:
                    self.assertTrue(0 <= u <= 1 and 0 <= v <= 1 and v+rho*u <= 1)
                path = [(0, 0)] + [point(i, *p) for i, p in enumerate(poses)] + [(0, 0)]
                cost = 4*n+3+sum(abs(x-u)+abs(y-v) for (x, y), (u, v) in pairwise(path))
                self.assertEqual(cost, price)
                d = rho.denominator**(4*n-3)
                self.assertEqual(poses[-3][1].denominator, d)
                self.assertEqual(price.denominator, d//(2 if d % 2 == 0 else 1))

    def test_linear_program(self):
        # This solver only sees the four vertices of each opening and the word.
        # Compare a global minimum, then inspect the forced interior samples.
        for rho in [Q(1, 2), Q(2, 3)]:
            gate = Gate(windows(rho), [(1, 1)], [1])
            for n in range(1, 3 if '--full' in sys.argv else 2):
                word = (1, 2, 3, 4)*n+(1,)
                result = gate.solve(word)
                price, poses = witness(n, rho)
                self.assertEqual(result['costs'], (price,))
                for i in range(1, len(poses)-2):
                    self.assertEqual(result['poses'][i], point(i, *poses[i]))


if __name__ == '__main__':
    unittest.main(argv=[sys.argv[0]])
