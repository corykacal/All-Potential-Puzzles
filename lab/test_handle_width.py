"""Check exact threshold inversion and extreme numbers of box handles."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
import unittest

if __package__:
    from .box_readings import learn, travel
    from .window_parity import chains, twins
else:
    from box_readings import learn, travel
    from window_parity import chains, twins


def moments(single, interactions):
    """Subset inversion for exact neutral sets, including singleton diagonals."""
    n = len(single)
    result = {}
    for i in range(n):
        for j in range(i, n):
            excluded = (1 << i) | (1 << j)
            table = {s: (single[i] if i == j and s == 0 else interactions[i, j, s])
                     for s in range(1 << n) if not s & excluded}
            for k in range(n):
                if not excluded >> k & 1:
                    for s in table:
                        if not s >> k & 1:
                            table[s] -= table[s | (1 << k)]
            for s, value in table.items():
                if value:
                    result[i, j, s] = value
    return result


def measured(boxes, prices):
    return moments(*learn(len(boxes), 1, lambda w: travel(w, boxes, weights=prices)))


def grouped(groups, meters, independent):
    """One chain per group, with suffix coefficient vectors 1+e_i or 1."""
    labels = list(product(range(groups), range(meters)))
    handles = list(product(range(groups), range(meters if independent else 1)))

    def level(g, j, group, end):
        if g != group:
            return 0
        if not independent:
            return Q(end+1, 2)
        # Prices are 1+2e_j. Each band contributes a positive multiple
        # of every price vector. Group positions are prefix sums of widths.
        return (Q(end+1, meters+2) + int(j <= end))/4

    boxes = [[(level(g, j, group, end),)*2 for g, j in handles] for group, end in labels]
    prices = [[1+2*int(independent and i == j) for _, j in handles] for i in range(meters)]
    return boxes, prices


class WidthTests(unittest.TestCase):
    def test_parity_minima(self):
        for n in range(3, 7):
            s = 2*((n-1)//2)
            r = s//2
            d = comb(s, r)
            for parity, source in enumerate(twins(n)[:2]):
                hidden = [[mask for mask in c if mask.bit_count() % 2 == parity]
                          for c in chains(s)]
                active = [chain for chain in hidden if chain]
                expected = d if r % 2 == parity else comb(s, r-1)
                self.assertEqual(len(active), expected)
                fitted = [[box[0]] for box in source]
                for chain in active:
                    # Share the full baseline so every interval has positive width.
                    extra = Q(d, expected)
                    high = extra + len(chain)
                    fitted[0].append((high, high+1))
                    for i in range(1, n):
                        count = sum((mask >> (i-1)) & 1 for mask in chain)
                        fitted[i].append((0, extra + count if i <= s else high))
                self.assertTrue(all(lo < hi for box in fitted for lo, hi in box))
                a = measured(source, [1]*(d+1))
                b = measured(fitted, [1]*(expected+1))
                self.assertEqual(a, b)
                self.assertEqual(a[1, 1, 0]-a[0, 1, 0], 2)
                self.assertTrue(all(a[0, i, 0] == 2 for i in range(1, n)))
                self.assertTrue(all(not (i == 0 < j and free) for i, j, free in a))

    def test_sharp_factor(self):
        for groups, m in [(1, 1), (3, 1), (1, 3), (2, 2), (2, 3)]:
            labels = list(product(range(groups), range(m)))
            for independent in (False, True):
                boxes, prices = grouped(groups, m, independent)
                dim = groups*(m if independent else 1)
                self.assertEqual(len(boxes[0]), dim)
                for a, b in combinations(boxes + [[(0, 0)]*dim], 2):
                    self.assertTrue(any(x[1] < y[0] or y[1] < x[0] for x, y in zip(a, b)))
                for k, cost in enumerate(prices):
                    self.assertTrue(all(x > 0 for x in cost))
                    expect = {(i, j, 0): end+1+int(independent and k <= end)
                              for i, (g, end) in enumerate(labels)
                              for j, (h, _) in enumerate(labels) if i <= j and g == h}
                    self.assertEqual(measured(boxes, cost), expect)

    def test_exposed_free_sets_and_nested_bands(self):
        # Threshold bands [0,1], [1,2], [2,3], [3,4], [4,5].
        # Clipping the last upper endpoint drops only empty high sets.
        uncut = [[(1, 2)], [(3, 4)], [(5, 6)]]
        clipped = [[(1, 2)], [(3, 4)], [(5, 5)]]
        expect = {(i, j, 0): 2*(i+1) for i in range(3) for j in range(i, 3)}
        expect.update({(1, 1, 1): 2, (1, 2, 1): 2, (2, 2, 1): 2, (2, 2, 2): 2})
        for game in (uncut, clipped):
            self.assertEqual(measured(game, [1]), expect)


if __name__ == '__main__':
    unittest.main()
