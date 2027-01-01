"""Check curved-gate errors in the original travel units."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .curved_gate import board, cost, lift, totals, uniform
else:
    from curved_gate import board, cost, lift, totals, uniform


class CurvedGate(unittest.TestCase):
    def test_exact_error(self):
        for n in range(1, 13):
            knots = uniform(n)
            model = board(knots)
            self.assertEqual(model['max_total_overcharge'], [F(1, 32*n*n), F(1, 16*n*n)])
            largest = [0, 0]
            for a, b in zip(knots, knots[1:]):
                for k in range(17):
                    t = a+(b-a)*k/16
                    support = lift(model, t)
                    self.assertTrue(len(support) == 1 or tuple(support) in model['allowed_pairs'])
                    self.assertEqual(sum(support.values()), 1)
                    self.assertEqual(sum(knots[i]*w for i, w in support.items()), t)
                    delta = [v-u for u, v in zip(totals(t), cost(model, t))]
                    self.assertEqual(delta, [2*(t-a)*(b-t), 4*(t-a)*(b-t)])
                    largest = [max(u, v) for u, v in zip(largest, delta)]
            self.assertEqual(largest, model['max_total_overcharge'])

    def test_prescribed_cutoffs(self):
        knots = [F(1, 4), F(2, 7), F(1, 3), F(7, 16), F(1, 2)]
        model = board(knots)
        for t in uniform(80)+knots:
            a, b = cost(model, t)
            c, d = totals(t)
            for left, right in product(knots, repeat=2):
                u = totals(right)[0]
                v = totals(left)[1]
                self.assertEqual(a <= u and b <= v, left <= t <= right)
                self.assertEqual(c <= u and d <= v, left <= t <= right)

    def test_unlisted_failure(self):
        t = F(3, 8)
        self.assertTrue(all(a < b for a, b in zip(totals(t), cost(board(uniform(1)), t))))
        self.assertEqual(totals(t), cost(board(uniform(2)), t))
        with self.assertRaises(ValueError):
            board([F(1, 4), F(1, 4), F(1, 2)])


if __name__ == '__main__':
    unittest.main()
