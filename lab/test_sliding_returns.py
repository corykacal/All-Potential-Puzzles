"""Three Shunts. Independent rational-grid and interval checks, no dependencies."""
from fractions import Fraction as Q
from itertools import pairwise, product
import unittest


def splits(q, n):
    if n == 1:
        yield (q,)
        return
    for x in range(q+1):
        for tail in splits(q-x, n-1):
            yield (x,)+tail


def travel(schedule):
    home = (0,)*len(schedule[0])
    return tuple(sum(abs(b-a) for a, b in pairwise(column))
                 for column in zip(home, *schedule, home))


def reduced(n, size, word=()):
    if len(word) == size:
        yield word
    else:
        for i in range(n):
            if not word or word[-1] != i:
                yield from reduced(n, size, word+(i,))


def greedy(word, n):
    """Choose a missing channel for the longest possible next block."""
    chosen = []
    start = 0
    while start < len(word):
        end = start
        absent = set(range(n))
        while end < len(word) and absent != {word[end]}:
            absent.discard(word[end])
            end += 1
        chosen.extend([min(absent)]*(end-start))
        start = end
    return chosen


def bands(caps):
    """Each tuple gives channel, start, stop (exclusive), lower and upper height."""
    for j, column in enumerate(zip(*caps)):
        for lo, hi in pairwise(sorted({0, *column})):
            start = None
            for t, x in enumerate((*column, 0)):
                if x >= hi and start is None:
                    start = t
                if x < hi and start is not None:
                    yield j, start, t, lo, hi
                    start = None


def peaks(caps, schedule):
    return [max(max(0, min(row[j], hi)-lo) for row in schedule[a:b])
            for j, a, b, lo, hi in bands(caps)]


def recover(caps, allocation, mass=1):
    """Greedy reconstruction from any feasible interval cover."""
    blocks = list(bands(caps))
    if len(blocks) != len(allocation) or any(
            not 0 <= y <= hi-lo for y, (_, _, _, lo, hi) in zip(allocation, blocks)):
        raise ValueError('Invalid interval capacities')
    schedule = []
    loads = [0]*len(blocks)
    for t, row in enumerate(caps):
        pose = [0]*len(row)
        live = [i for i, (_, a, b, _, _) in enumerate(blocks) if a <= t < b]
        remaining = mass-sum(loads[i] for i in live)
        for i in live:
            amount = min(remaining, allocation[i]-loads[i])
            loads[i] += amount
            remaining -= amount
            pose[blocks[i][0]] += loads[i]
        if remaining:
            raise ValueError('Uncovered visit')
        schedule.append(tuple(pose))
    return schedule


class ShuntsTest(unittest.TestCase):
    def test_tariffs(self):
        for tariff in (Q(2), Q(4), Q(5), Q(6), Q(8), Q(11), Q(1000)):
            v = min(1, 4/tariff)
            z = [(0, 1-v, v), (1-v, 0, v), (1-v, v, 0), (0, 1, 0), (1, 0, 0)]
            self.assertTrue(all(row[i] == 0 and sum(row) == 1 for row, i in zip(z, (0, 1, 2, 0, 1))))
            x, y, blue = travel(z)
            self.assertEqual((x, y, blue), (4-2*v, 4-2*v, 2*v))
            self.assertEqual(max(17+2*(x+y+blue), 17+x+y+tariff*blue), max(29, 33-16/tariff))

    def test_detents(self):
        # Enumerate every legal five-visit record independently of the formula.
        for q in range(1, 9):
            poses = list(splits(q, 3))
            rows = [[p for p in poses if p[i] == 0] for i in (0, 1, 2, 0, 1)]
            best = set()
            best_cap = 1000*q
            for history in product(*rows):
                x, y, z = travel(history)
                a, b = 17*q+2*(x+y+z), 17*q+x+y+8*z
                best_cap = min(best_cap, max(a, b))
                self.assertGreaterEqual(a, 29*q)
                self.assertGreaterEqual(b, 25*q)
                self.assertGreaterEqual(3*a+b, 124*q)
                if 3*a+b == 124*q:
                    best.add((a, b))
            self.assertEqual(best, {(33*q-4*i, 25*q+12*i) for i in range(q+1)})
            self.assertEqual(best_cap, 31*q+2*(q % 2))

    def test_scalar_threshold(self):
        # Cache all transfers on a simplex grid, then optimize each word.
        count = 0
        for n, q, maxlen in [(3, 6, 7), (4, 4, 5), (5, 5, 3)]:
            poses = list(splits(q, n))
            distance = {(a, b): sum(abs(x-y) for x, y in zip(a, b))
                        for a, b in product(poses, repeat=2)}
            for height in range(q//n+1):
                allowed = [[p for p in poses if p[i] <= height] for i in range(n)]
                for size in range(1, maxlen+1, 2):
                    for word in reduced(n, size):
                        count += 1
                        costs = {p: q for p in allowed[word[0]]}
                        for i in word[1:]:
                            costs = {p: min(c+distance[s, p] for s, c in costs.items())
                                     for p in allowed[i]}
                        route = greedy(word, n)
                        switches = sum(a != b for a, b in pairwise(route))
                        expected = 2*q+2*switches*(q-n*height)
                        self.assertEqual(min(costs.values())+q, expected)
        self.assertEqual(count, 3*255+2*364+2*85)

    def test_general_cover(self):
        # Integer half-units, three channels, varying upper stops on four visits.
        caps = [(0, 2, 1), (1, 1, 2), (2, 0, 2), (2, 1, 0)]
        poses = list(splits(2, 3))
        rows = [[p for p in poses if all(x <= y for x, y in zip(p, cap))] for cap in caps]
        blocks = list(bands(caps))
        for history in product(*rows):
            allocation = peaks(caps, history)
            new = recover(caps, allocation, 2)
            self.assertTrue(all(x <= y for x, y in zip(travel(new), travel(history))))
        passed = failed = 0
        for loads in product(*(range(hi-lo+1) for _, _, _, lo, hi in blocks)):
            if min(sum(y for y, (_, a, b, _, _) in zip(loads, blocks) if a <= t < b)
                   for t in range(len(caps))) < 2:
                with self.assertRaises(ValueError):
                    recover(caps, loads, 2)
                failed += 1
                continue
            passed += 1
            new = recover(caps, loads, 2)
            for pose, valid in zip(new, rows):
                self.assertIn(pose, valid)
            for j, v in enumerate(travel(new)):
                self.assertLessEqual(v, 2*sum(y for y, row in zip(loads, blocks) if row[0] == j))
        self.assertGreater(min(passed, failed), 0)


if __name__ == '__main__':
    unittest.main()
