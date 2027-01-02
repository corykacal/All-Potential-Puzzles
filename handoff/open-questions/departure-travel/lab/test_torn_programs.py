"""python3 -B -m unittest lab.test_torn_programs   (about three seconds)"""
import unittest
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
try: from lab import torn_programs as t
except ImportError: import torn_programs as t


class TornPrograms(unittest.TestCase):
    def test_four_programs(self):
        self.assertTrue(t.mixture_below(Q(59164, 10000)))
        self.assertFalse(t.mixture_below(Q(59160, 10000)))

    def test_integer_rules(self):
        self.assertGreater(t.integer_rules_floor(), Q(59171, 10000))

    def test_cell(self):
        e = [x[1] for x in t.TEARS]
        cross = lambda p, q: p[0] * q[1] - p[1] * q[0]
        self.assertEqual(cross(e[0], e[1]) + cross(e[1], e[2]) + cross(e[0], e[2]), 1)
        self.assertTrue(min(cross(e[0], e[1]), cross(e[1], e[2]), cross(e[0], e[2])) > 0)
        self.assertEqual(tuple(a + b for a, b in zip(e[1], e[2])), (-1, 1))
        self.assertEqual(tuple(a - b for a, b in zip(e[2], e[0])), (-2, 1))
        self.assertEqual(tuple(a + b for a, b in zip(e[0], e[1])), (1, 0))

    def test_tour(self):
        self.assertGreater(t.tour_floor(0.00187)[0] - t.tour_floor(0.00187)[1], 7e-5)

    def test_loop_family(self):
        self.assertEqual(t.loop_test((2, 3, 4), (1, 1, 2)), (False, Q(174, 5)))
        for s in range(2, 9):
            v = (s, s + 1, 3 * s + 1)
            self.assertEqual(t.loop_test(v, (1, 1, 3)), (True, Q(11 * t.dot(v, v), 6)))

    def test_small_generators(self):
        good = {}
        for v in combinations(range(1, 8), 3):
            if gcd(*v) > 1: continue
            for x in product(range(-3, 4), repeat=3):
                if any(x) and gcd(*x) == 1:
                    r = t.loop_test(v, x)
                    if r and r[0]: good.setdefault(v, set()).add(r[1])
        self.assertTrue(all(len(p) == 1 for p in good.values()))
        print({v: str(min(p)) for v, p in good.items()})


if __name__ == "__main__":
    unittest.main()
