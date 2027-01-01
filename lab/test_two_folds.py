"""Check both starting letters using complete unrestricted rational programs."""
from fractions import Fraction as Q
from itertools import product
from math import ceil
import sys
import unittest

if __package__:
    from .two_folds import Folds, counter, delayed, visits
else:
    from two_folds import Folds, counter, delayed, visits

FULL = '--full' in sys.argv
if FULL:
    sys.argv.remove('--full')


class FoldTest(unittest.TestCase):
    def exact(self, model, r, first):
        optimum, table = model.solve_full(r, first)
        expected = model.price(r, first)
        self.assertEqual(optimum, expected)
        orbit = model.witness(r, first)
        self.assertEqual(model.check(orbit, first), expected)
        if model.bound < 1:
            self.assertEqual(table[r][:-1], orbit[r][:-1])

    def test_small_lp(self):
        linear = Folds((Q(3, 2),), [[(Q(2, 3),)]])
        piecewise = Folds((2, 1), [[(Q(1, 2), 0), (Q(1, 6), Q(1, 6))],
                                   [(Q(1, 3), 0), (0, Q(1, 5))]])
        for model, first, r in product((linear, piecewise), 'AB', range(3)):
            self.exact(model, r, first)
        for clipped, first, r in product((False, True), 'AB', (1, 2)):
            self.exact(delayed(2, clipped), r, first)
        if FULL:
            for clipped, first, r in product((False, True), 'AB', (2, 3)):
                self.exact(delayed(3, clipped), r, first)
            for clipped, first in product((False, True), 'AB'):
                self.exact(counter(0, clipped), 1, first)

    def test_first_difference(self):
        for n, first in product([1, 2, 3, 5, 17, 40], 'AB'):
            left, right = delayed(n, False), delayed(n)
            self.assertEqual((left.bound, right.bound), (Q(3, 4),)*2)
            self.assertEqual(left.orbit(n), right.orbit(n))
            for r in range(n):
                self.assertEqual(left.price(r, first), right.price(r, first))
            expected = Q(1, 2**n * (2**n+2))
            self.assertEqual(right.price(n, first)-left.price(n, first), expected)
        self.assertEqual(delayed(3, False).price(3, 'B'), Q(5659, 128))
        self.assertEqual(delayed(3, True).price(3, 'B'), Q(28303, 640))

    def test_even_slider_blocks(self):
        for clipped, first, r in product((False, True), 'AB', range(3 if FULL else 1)):
            model = delayed(2, clipped)
            optimum, table = model.solve_full(r, first, even=True)
            self.assertEqual(len(table), 2*r+2)
            self.assertEqual(optimum, model.price(r, first, even=True))
            replay = model.witness(r, first, even=True)
            self.assertEqual(optimum, model.check(replay, first, even=True))

    def test_grid_invisibility(self):
        for d, n in ((1, 3), (8, 6), (100, 10)):
            plain, cut = delayed(n, False), delayed(n)
            for first, r in product('AB', range(n+7)):
                a, b = plain.price(r, first), cut.price(r, first)
                self.assertEqual(ceil(d*a), ceil(d*b))
                self.assertEqual(a < b, r >= n)
                if r < n:
                    self.assertEqual(plain.witness(r, first), cut.witness(r, first))

    def test_decrement(self):
        for a, b in [(0, 0), (1, 2), (4, 0), (5, 10), (12, 3), (73, 0)]:
            m = max(1, a, b)
            free, cut = counter(a, False, b), counter(a, True, b)
            self.assertEqual((free.bound, cut.bound), (Q(2, 27),)*2)
            p, q = free.orbit(a+3), cut.orbit(a+3)
            self.assertEqual(p[:a+2], q[:a+2])
            for t, (x, y) in enumerate(zip(p, q)):
                target = (max(0, a-t), b, int(t <= a), int(t > a))
                for z in (x, y):
                    decoded = tuple((z[i]-z[i+1])*m*216**t for i in range(0, 8, 2))
                    self.assertEqual(decoded, target)
            for first in 'AB':
                r = a+1
                self.assertEqual(free.price(r-1, first), cut.price(r-1, first))
                self.assertEqual(cut.price(r, first)-free.price(r, first), Q(2, m*216**(r+1)))

    def test_contraction_boundary(self):
        for b, first in product((Q(1, 2), Q(501, 1000), 1), 'AB'):
            model = Folds((1, 1), [[(Q(1, 2), 0)], [(b, 0)]])
            original = model.witness(1, first)
            changed = list(original)
            middle = visits(1, first)[1]
            changed[1] = model.pose(middle, (1, b), (Q(1, 2), b), original[1][-1])
            self.assertNotEqual(changed[1], original[1])
            cost = model.check(changed, first)
            self.assertEqual(cost, 34-4*b+2*(first == 'B'))
            self.assertEqual(cost, model.solve_full(1, first)[0])
            if b == Q(1, 2):
                self.assertEqual(cost, model.price(1, first))
            else:
                self.assertEqual(model.check(original, first)-cost, b-Q(1, 2))
                with self.assertRaises(ValueError):
                    model.price(1, first)

    def test_reject(self):
        for rows in [[], [[]], [[(1, 2)]], [[(-1,)]], [[(0,)]], [[(2,)]]]:
            with self.assertRaises(ValueError):
                Folds((1,), rows)
        with self.assertRaises(ValueError):
            delayed(2).check([(3, 3, 2, 2, 1)])
        with self.assertRaises(ValueError):
            delayed(2).check(delayed(2).witness(1), 'B')


if __name__ == '__main__':
    unittest.main()
