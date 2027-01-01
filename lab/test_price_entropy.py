"""Cross-check scalar interval certificates and opposing meter choices."""
from fractions import Fraction as Q
from math import exp, log
import unittest

if __package__:
    from .convex_words import Gate
    from .price_entropy import block_rate, examples, rate, subcritical, words
    from .signed_gates import Machine
else:
    from convex_words import Gate
    from price_entropy import block_rate, examples, rate, subcritical, words
    from signed_gates import Machine


class PriceEntropy(unittest.TestCase):
    def test_through_trip(self):
        easy, hard = [Machine(w, [1]*3, 1) for w in examples()]
        self.assertEqual((easy.price((0, 2, 1)), hard.price((0, 2, 1))), (9, 11))
        for n in range(1, 8):
            for w in words(3, n):
                hits = sum(y == 2 and x != z for x, y, z in zip(w, w[1:], w[2:]))
                self.assertEqual(hard.price(w)-easy.price(w), 2*hits)
        for w in examples():
            gate = Gate(w, [[1]*3], [1])
            machine = Machine(w, [1]*3, 1)
            for route in words(3, 3):
                bill = gate.solve([a+1 for a in route])['costs'][0]
                self.assertEqual(machine.price(route), bill)

    def test_three_branch_formula(self):
        for i, w in enumerate(examples()):
            lo, hi = rate(Machine(w, [1]*3, 1), bits=24)
            self.assertLessEqual(hi-lo, Q(1, 1 << 24))

            def f(t):
                return sum(exp(-cost*t) for cost in [3, 4, 4+2*i])

            self.assertGreater(f(lo), 1)
            self.assertLess(f(hi), 1)
            a, b = block_rate(Gate(w, [[1]*3], [1]), 2)
            self.assertLessEqual(a, lo)
            self.assertLessEqual(hi, b)
            if i == 0:
                self.assertEqual((a, b), (lo, hi))

    def test_charge_scale(self):
        points = [[(0,)], [(1,)], [(2,)]]
        for k in [1, 2]:
            self.assertEqual(rate(Machine(points[:k], [1], 2)), (0, 0))
            self.assertEqual(block_rate(Gate(points[:k], [[1]], [2]), 1), (0, 0))
        equal = [[(1, 0, 0)], [(0, 1, 0)], [(0, 0, 1)]]
        for c in [Q(1, 20), Q(2, 3), 2]:
            lo, hi = rate(Machine(equal, [c]*3, c))
            self.assertLess(lo, log(2)/(3*c))
            self.assertGreater(hi, log(2)/(3*c))

    def test_spectral_test(self):
        self.assertTrue(subcritical([[0, 4], [Q(1, 8), 0]]))
        self.assertFalse(subcritical([[0, 4], [Q(1, 4), 0]]))
        self.assertFalse(subcritical([[0, 4], [Q(1, 2), 0]]))
        self.assertFalse(subcritical([[Q(1, 2), 0], [0, 2]]))

    def test_common_meter_choice(self):
        rates = [[1, 1, 3]*3, [1, 3, 1]*3]

        def e(j):
            return tuple(int(i == j) for i in range(9))

        for offsets, joint in [([0], 11), ([1, 2], 17)]:
            windows = [[e(3*i+j) for j in offsets] for i in range(3)]
            word = [1, 2, 3]
            for row in rates:
                self.assertEqual(Gate(windows, [row], [1]).solve(word)['excess'], 11)
            gate = Gate(windows, rates, [1, 1])
            self.assertEqual(gate.solve(word)['excess'], joint)
            with self.assertRaises(ValueError):
                block_rate(gate, 1)


if __name__ == '__main__':
    unittest.main()
