"""Exact crossing records, including all ties, for the Offset guide puzzle."""
from fractions import Fraction as Q
from itertools import product
import unittest

if __package__:
    from .convex_words import Gate
    from .poly_gate import compile_board
else:
    from convex_words import Gate
    from poly_gate import compile_board


def guide(first, length):
    return [first ^ (j % 2) for j in range(length)]


def pose(slot, tick, ticks):
    if slot == 0:
        return tick, ticks-tick, tick
    return tick, tick, ticks+tick


def record_dp(first, k, price, ticks):
    """Minimum bill and number of minimizing sampled records by direct transitions."""
    price = Q(price)
    p, q = price.numerator, price.denominator
    home = (0, 0, 0)

    def transfer(a, b):
        return p*(abs(a[0]-b[0])+abs(a[1]-b[1])) + q*abs(a[2]-b[2])

    def arrive(at):
        candidates = [(cost+transfer(prev, at), count)
                      for prev, (cost, count) in states.items()]
        best = min(x for x, _ in candidates)
        return best, sum(n for x, n in candidates if x == best)

    states = {home: (0, 1)}
    for slot in guide(first, 2*k+1):
        points = [pose(slot, i, ticks) for i in range(ticks+1)]
        states = {point: arrive(point) for point in points}
    bill, count = arrive(home)
    return Q(bill, ticks*q)+2*k+3, count


def prediction(first, k, price, ticks=None):
    price = Q(price)
    center = 4*k+4+2*price
    slope = 2*(k-first)*(price-1)+1-2*first
    if slope <= 0:
        return center+slope
    return center+(slope/ticks if ticks and ticks % 2 else 0)


def expected_ties(first, k, price, ticks):
    slope = 2*(k-first)*(price-1)+1-2*first
    if slope < 0:
        gaps = [ticks]
    elif slope > 0:
        gaps = [ticks % 2]
    else:
        gaps = range(ticks % 2, ticks+1, 2)
    return len(gaps) if first else sum((g+1)**2 for g in gaps)


class OffsetTest(unittest.TestCase):
    def test_every_optimal_record(self):
        count = 0
        for k in range(1, 9):
            rates = {Q(1, 8), Q(1, 2), Q(5, 8), Q(3, 4), Q(7, 8), Q(1), Q(9, 8),
                     Q(5, 4), Q(3, 2), Q(2), Q(7), 1-Q(1, 2*k)}
            if k > 1:
                rates.add(1+Q(1, 2*k-2))
            for first, ticks, price in product((0, 1), range(1, 13), sorted(rates)):
                actual = record_dp(first, k, price, ticks)
                expected = prediction(first, k, price, ticks), expected_ties(first, k, price, ticks)
                self.assertEqual(actual, expected, (first, k, price, ticks))
                count += 1
        self.assertEqual(count, 2328)

    def test_continuous_program(self):
        windows = [[pose(slot, i, 1) for i in (0, 1)] for slot in (0, 1)]
        for rate in [Q(1, 2), Q(3, 4), Q(1), Q(5, 4), Q(3, 2), Q(4)]:
            gate = Gate(windows, [[rate, rate, 1]], [1])
            for first, k in product((0, 1), range(1, 4)):
                slots = guide(first, 2*k+1)
                result = gate.solve([s+1 for s in slots])
                self.assertEqual(result['costs'][0], prediction(first, k, rate))
                if first == 0 and rate >= 1:
                    self.assertTrue(all(x == y == Q(1, 2) for x, y, _ in result['poses']))

    def test_unit_prices_with_repeated_pairs(self):
        for m in (1, 2, 4, 8, 16, 32, 64):
            half, _ = record_dp(0, m, m, 2)
            whole, _ = record_dp(0, m, m, 1)
            self.assertEqual(half, 6*m+4)
            self.assertEqual(whole, 2*m*m+4*m+5)
            self.assertGreater(whole/half, Q(m, 3))

    def test_solid_windows(self):
        board = compile_board({'outer': [1, 1, 2], 'rail_price': [1], 'prices': [[1]]*3,
                               'cells': [[[-1, -1, 0, -1], [-1, 0, 1, 0]],
                                         [[-1, 1, 0, 0], [1, 0, -1, -1]]]})
        windows = [[c['vertex'] for c in board['controls'] if c['face'] == (i,)] for i in (0, 1)]
        self.assertEqual([len(w) for w in windows], [5, 4])
        self.assertEqual(len(board['controls']), 9)
        self.assertTrue(all(x.denominator == 1 for w in windows for p in w for x in p))
        gate = Gate(windows, [[1, 1, 1]], [1])
        self.assertEqual(gate.solve([1, 2, 1])['costs'], (10,))
        # For each B pose independently optimize both symmetric A endpoints.
        for d in range(1, 8):
            box = list(product(range(d+1), range(d+1), range(2*d+1)))
            a = [(x, y, z) for x, y, z in box if x+y >= d and z <= x]
            b = [(x, y, z) for x, y, z in box if y <= x and z >= d+x]
            cost = min(sum(u)+sum(abs(i-j) for i, j in zip(u, v)) for u in a for v in b)
            self.assertEqual(5*d+2*cost, 10*d+d % 2)

    def test_both_directions(self):
        for first, price, critical, sign in [(0, Q(7, 8), 4, -1), (1, Q(9, 8), 5, 1)]:
            for k in range(1, 10):
                whole, _ = record_dp(first, k, price, 1)
                half, _ = record_dp(first, k, price, 2)
                self.assertEqual(whole > half, sign*(k-critical) > 0)


if __name__ == '__main__':
    unittest.main()
