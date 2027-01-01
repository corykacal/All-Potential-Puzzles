"""Independent checks of simultaneous prices for convex-window gate words."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .convex_words import Gate
else:
    from convex_words import Gate


def reduced(word):
    stack = []
    for a in word:
        if stack and stack[-1] == a:
            stack.pop()
        else:
            stack.append(a)
    return tuple(stack)


def interval_cost(word, intervals):
    # Endpoints suffice for the one-dimensional minimum. On each ordering
    # of the sample values the objective is linear and some optimum moves
    # every tied block onto a boundary value.
    grid = sorted({x for interval in intervals for x in interval})
    choices = [[x for x in grid if a <= x <= b] for a, b in (intervals[i-1] for i in word)]
    return min(sum(abs(a-b) for a, b in zip((0,)+route, route+(0,)))
               for route in product(*choices))


def tagged(d):
    # A tag e_i followed by a simplex pose with its i coordinate at most d.
    windows = []
    for i in range(3):
        tag = tuple(int(i == j) for j in range(3))
        windows.append([tag+tuple(u if k == i else 1-u if k == j else 0 for k in range(3))
                        for u in sorted({F(0), d}) for j in range(3) if i != j])
    prices = [[1, 1, 1]+[1+3*(j == k) for k in range(3)] for j in range(3)]
    return Gate(windows, prices, [1]*3)


class ConvexWords(unittest.TestCase):
    def test_all_raw_traces(self):
        intervals = [(1, 2), (3, 4), (F(9, 2), 5)]
        gate = Gate([[(a,), (b,)] for a, b in intervals], [[1]], [2])
        costs = {}
        for n in (1, 3, 5):
            for w in product((1, 2, 3), repeat=n):
                cost = 2*(n+2)+interval_cost(w, intervals)
                label = reduced(w)
                costs[label] = min(costs.get(label, cost), cost)
        # Seven crossings require at least 18 rail units and at least 2
        # handle units. The comparison exhausts all words at these caps.
        for cap in [8, 14, 17, 19]:
            self.assertEqual(set(gate.components([cap])),
                             {w for w, price in costs.items() if price <= cap})

    def test_nonlocal_switches(self):
        gate = Gate([[(0, 1)], [(1, 1), (3, 1)], [(4, 1)]], [(1, 1)], [1])
        # Closest consecutive pairs would give 5+1+1+1+5 = 13,
        # but any route must reach x=4 and y=1, and return.
        self.assertEqual(gate.solve((1, 2, 3))['costs'], (15,))
        self.assertEqual(gate.solve((1, 2, 3), [13])['excess'], 2)

    def test_fractional_meter_tradeoff(self):
        window = [[(1, 0), (0, 1)]]
        # If x+y=1 then the two prices are 7-2x and 5+2x.
        gate = Gate(window, [(1, 2), (2, 1)], [1, 1])
        self.assertEqual(gate.solve([1])['costs'], (6, 6))
        self.assertEqual(gate.solve([1], [5, 5])['excess'], 1)
        for i in range(12):
            x = F(i, 11)
            caps = [7-2*x, 5+2*x]
            self.assertEqual(gate.solve([1], caps)['poses'], ((x, 1-x),))
            caps[0] -= F(1, 10000)
            self.assertGreater(gate.solve([1], caps)['excess'], 0)

    def test_tagged_sweep(self):
        for d, cost in [(F(0), 19), (F(1, 6), 17), (F(1, 3), 15)]:
            self.assertEqual(tagged(d).solve([1, 2, 3])['costs'], (cost,)*3)

    def test_disjoint_hulls(self):
        with self.assertRaises(ValueError):
            Gate([[(0, 1), (2, 1)], [(1, 0), (1, 2)]], [[1, 1]], [1])
        with self.assertRaises(ValueError):
            Gate([[(1,), (2,)], [(2,), (3,)]], [[1]], [1])


if __name__ == '__main__':
    unittest.main()
