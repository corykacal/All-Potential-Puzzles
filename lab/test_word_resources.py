"""Falsification searches and geometry replays for research/words/word_resources.md."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial
import unittest

if __package__:
    from . import word_resources as wr
else:
    import word_resources as wr


class WordResources(unittest.TestCase):
    def test_arithmetic(self):
        b, r = Q(27, 20), Q(199, 200)
        self.assertLess(b**5, Q(9, 2))
        for s in range(4, 100):
            lhs = Q(8, 3) if s == 4 else s-Q(3, 2)
            self.assertLess(lhs, r*r*2*b**(s-3))
        for v in range(2, 100):
            self.assertLess(v, r**4*b**(v+1))
        self.assertLess(3*(Q(34, 25))**2, 6*r**3)
        self.assertLess(Q(9, 2), Q(34, 25)**5)

    def test_tags_and_failure(self):
        for k in (1, 2, 3, 9, 48, 97):
            tags = wr.price_tags(k)
            self.assertEqual(len(tags), k)
            self.assertIsNone(wr.collision(tags))
        for prices in combinations(range(7), 4):
            conflict = wr.collision([(i,) for i in prices])
            group = [a+b for a, b in product(prices, repeat=2)]
            largest = max(group.count(n) for n in set(group))
            self.assertEqual(conflict is None, largest == 2)
        self.assertGreater(wr.compare_bound(2, 5, 3), 0)
        self.assertEqual(wr.price_census((0,1,3), 5), (822048, 0))
        self.assertEqual(wr.price_census((0,1,2), 5), (238112, 1174))

    def test_boolean_lattice(self):
        for d in range(1, 7):
            maxima = wr.boolean_optima(d)
            self.assertEqual(maxima[-1], factorial(d))
            equality = {1+3*a+7*b for a in range(d+1)
                        for b in range(d+1) if 2*a+3*b == d}
            for size, count in enumerate(maxima):
                if count:
                    sign = wr.compare_bound(d, size, count)
                    self.assertLessEqual(sign, 0)
                    self.assertEqual(sign == 0, size in equality)
            if d == 6:
                self.assertEqual(maxima[13:16], [18, 24, 36])

    def test_both_mazes(self):
        data = wr.audit_tower((2,3,2))
        self.assertEqual((data['states'], data['edges'], data['boxes']), (14,20,316))
        self.assertEqual((data['charges'], data['tilts'], data['words']), ((3,3,1),84,24))
        self.assertGreater(wr.compare_bound(7, 13, 24), 0)

    def test_tradeoff(self):
        small = wr.station_costs(wr.tower([2]*12+[3]*8))
        cheap = wr.station_costs(wr.adjacent_swaps((0,1,2)*8+(0,1)*12))
        self.assertEqual(small, (93,144,2255,6879707136,(20,20,8)))
        self.assertEqual(cheap, (96,142,2228,7778742049,(20,20,8)))
        self.assertEqual(wr.compare_bound(48, small[0], small[3]), 0)
        self.assertGreater(wr.compare_bound(48, small[0], cheap[3]), 0)


if __name__ == '__main__':
    unittest.main()
