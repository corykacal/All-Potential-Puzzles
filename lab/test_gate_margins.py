"""Check strict cutoffs and a robust pair of winding boards."""
from fractions import Fraction as Q
from itertools import product
import unittest

if __package__:
    from .filtration import compile_board, turns
    from .gate_margins import assess
else:
    from filtration import compile_board, turns
    from gate_margins import assess


class Margins(unittest.TestCase):
    def test_two_laps(self):
        for word in ('++', '+-'):
            for grade in (0, 1):
                result = assess(compile_board(turns(word)), [grade], '1/25', '1/20', '1/50', '3/100')
                self.assertTrue(result['certified'])
                self.assertEqual(result['large_coordinate_margin'], Q(3, 50))

    def test_cannot_include_equality(self):
        # Two cheap incompatible controls can first meet at their midpoint.
        a = {'controls': [{'grade': [0]}]*2, 'allowed_pairs': [], 'rail_price': [1]}
        self.assertTrue(assess(a, [0], 0, Q(49, 100), 0, 0)['certified'])
        self.assertFalse(assess(a, [0], 0, Q(1, 2), 0, 0)['certified'])
        # A new expensive branch appears exactly at an allowed cost of 7/4.
        b = {'controls': [{'grade': [0]}, {'grade': [1]}],
             'allowed_pairs': [], 'rail_price': [2]}
        self.assertTrue(assess(b, [0], 0, Q(1, 4), 0, Q(74, 100))['certified'])
        self.assertFalse(assess(b, [0], 0, Q(1, 4), 0, Q(3, 4))['certified'])
        self.assertEqual(Q(1, 4)+2*Q(3, 4), Q(7, 4))

    def test_disparate_limits(self):
        # Enumerate an incomparable pair with distinct bad resources and
        # a comparable control underneath both. No cheap hiding by averaging.
        b = {'controls': [{'grade': g} for g in ([0, 0], [0, 1], [1, 0])],
             'allowed_pairs': [(0, 1), (0, 2)], 'rail_price': [2, 2]}
        r = assess(b, [0, 0], '1/10', '1/5', '1/10', '1/5')
        self.assertTrue(r['certified'])
        for units in product(range(12), repeat=3):
            if not (9 <= sum(units) <= 11 and min(units[1:]) <= 2):
                continue
            if all(9*sum(units)+10*v <= 120 for v in units[1:]):
                self.assertGreater(units[0], 0)


if __name__ == '__main__':
    unittest.main()
