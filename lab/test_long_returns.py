"""Check repeated convex contacts by optimizing the emitted cells directly."""
from fractions import Fraction as F
from itertools import accumulate, combinations, combinations_with_replacement, product
import json
import unittest

if __package__:
    from .long_returns import delay, encode, gate, optimal, profile
    from .poly_gate import compile_board
else:
    from long_returns import delay, encode, gate, optimal, profile
    from poly_gate import compile_board


def candidates(points):
    # Find all corner heights using supporting lines of the output geometry.
    source = json.loads(json.dumps(gate(points), default=encode))
    board = compile_board(source)
    heights = {v['vertex'][1] for v in board['controls']}
    width = board['source']['outer'][0]
    result = []
    for rows in board['source']['cells']:
        options = set()
        for y in heights:
            for x in {0, width} | {(c-b*y)/a for a, b, c in rows if a}:
                if 0 <= x <= width and all(a*x+b*y <= c for a, b, c in rows):
                    options.add((x, y))
        result.append(options)
    return result


def all_paths(points, visits):
    choices = candidates(points)
    # Allow a different contact at every visit.
    for start in (0, 1):
        dp = {(0, 0): 0}
        for i in range(2*visits+1-2*start):
            dp = {(x, y): min(c+abs(x-a)+abs(y-b) for (a, b), c in dp.items())
                  for x, y in choices[(start+i) % 2]}
            if i % 2 == 0:
                yield start, i//2+start, i+3+min(c+x+y for (x, y), c in dp.items())


def one_axis(windows, word):
    dp = {0: 0}
    for i in word:
        dp = {u: min(c+abs(v-u) for v, c in dp.items()) for u in windows[i]}
    return min(c+v for v, c in dp.items())


class LongReturns(unittest.TestCase):
    def check_paths(self, points, visits):
        for start, r, observed in all_paths(points, visits):
            field = 'B_first_cost' if start else 'A_first_cost'
            self.assertEqual(observed, optimal(points, r)[field] if r else 4)

    def test_first_separation(self):
        for n in range(1, 11):
            early, late = delay(n, True), delay(n, False)
            left = {(s, r): c for s, r, c in all_paths(early, n+2)}
            right = {(s, r): c for s, r, c in all_paths(late, n+2)}
            first = min(2*r+1-2*s for s, r in left if left[s, r] != right[s, r])
            self.assertEqual(first, 2*n+1)
            self.assertEqual(right[1, n+1], 6*n+9)
            self.assertEqual(left[1, n+1], 6*n+9-F(1, 2*n+1))
            self.assertTrue(all(c <= right[w] for w, c in left.items()))
            self.assertEqual(left[0, n+1], left[1, n+1]+2)
        self.assertEqual(optimal(delay(2, True), 3)['B_first_cost'], F(104, 5))

    def test_programmed_increments(self):
        for m in range(1, 5):
            for ascending in combinations_with_replacement((F(1, 2), 1, 2), m):
                d = list(reversed(ascending))
                points = profile(d)
                self.check_paths(points, m+2)
                total = 0
                for r, change in enumerate(d+[d[-1]]*2, 1):
                    total += change
                    self.assertEqual(optimal(points, r)['B_first_cost'], 2*r+3+2*total)
        with self.assertRaises(ValueError):
            profile([1, 2])

    def test_compact_cover(self):
        # One instance of every equality/drop pattern up to eight increments.
        for m in range(1, 9):
            for drops in product((0, 1), repeat=m-1):
                d = list(accumulate((-i for i in drops), initial=m))
                targets = list(accumulate(d+[d[-1]], initial=0))
                full = profile(d)[:-1]
                small = profile(d, compact=True)[:-1]
                self.assertEqual([min(y+r*g for y, g in small)
                                  for r in range(len(targets))], targets)
                covers = [{r for r, v in enumerate(targets) if y+r*g == v}
                          for y, g in full]
                best = next(k for k in range(1, len(covers)+1)
                            if any(len(set.union(*group)) == len(targets)
                                   for group in combinations(covers, k)))
                self.assertEqual(len(small), best)
        self.check_paths(profile([5, 4, 3, 2, 1], compact=True), 7)

    def test_slope_bound(self):
        for q in range(1, 9):
            flat = [(F(0), F(2)), (F(1), F(2))]
            tilt = [(F(0), F(2)), (F(1), 2-F(1, q))]
            self.check_paths(tilt, q+1)
            for r in range(1, q+1):
                self.assertEqual(optimal(flat, r)['B_first_cost'], optimal(tilt, r)['B_first_cost'])
            self.assertLess(optimal(tilt, q+1)['B_first_cost'], optimal(flat, q+1)['B_first_cost'])

    def test_one_handle_intervals(self):
        windows = [range(1, 4), range(5, 7), range(10, 14)]
        for length in (1, 3, 5, 7):
            for word in product(range(len(windows)), repeat=length):
                if any(a == b for a, b in zip(word, word[1:])):
                    continue
                after = one_axis(windows, word)
                ids = (-1, *word, -1)
                formula = 0
                for a, b, c in zip(ids, ids[1:], ids[2:]):
                    if a < b > c:
                        formula += 2*min(windows[b])
                    elif a > b < c:
                        formula -= 2*max(windows[b])
                self.assertEqual(after, formula)

    def test_anonymous_box_obstruction(self):
        # Two channels on two handles. A fixed selector separates the boxes.
        intervals = [range(a, b+1) for a, b in combinations_with_replacement(range(4), 2)]
        selector = [(1,), (2,)]
        for a, b in product(intervals, repeat=2):
            costs = []
            for n in (1, 3, 5, 7, 9):
                for start in (0, 1):
                    word = [(start+i) % 2 for i in range(n)]
                    costs.append(n+2+one_axis(selector, word)+2*one_axis((a, b), word))
            costs.sort()
            gap = 1+2*max(0, a[0]-b[-1], b[0]-a[-1])
            self.assertEqual({y-x for x, y in zip(costs[2:], costs[4:])}, {2+2*gap})
        # A 33.8 limit allows at most 31 crossings from rail travel alone.
        prices = sorted(v for _, _, v in all_paths(delay(2, True), 16))
        self.assertEqual(prices[:6], [4, 9, 11, 15, 17, F(104, 5)])
        self.assertNotEqual(prices[4]-prices[2], prices[5]-prices[3])
        limit = F(169, 5)
        self.assertEqual(sum(v <= limit for v in prices), 10)
        singles = [prices[i] for i in (0, 1, 5)]
        guaranteed = sum(sum(word) <= limit and word[0] != word[1] != word[2]
                         for word in product(singles, repeat=3))
        self.assertGreater(3+guaranteed, 10)

    def test_one_axis_replacement(self):
        # Double all handle positions to enumerate half-integer contacts.
        for b, a in combinations_with_replacement(range(1, 6), 2):
            windows = [range(1, 3+2*(a-b)), (2+2*a, 3+2*a)]
            for start, r, travel in all_paths(profile([a, b]), 5):
                n = 2*r+1-2*start
                word = [(start+i) % 2 for i in range(n)]
                self.assertEqual(travel, n+2+F(one_axis(windows, word), 2))


if __name__ == '__main__':
    unittest.main()
