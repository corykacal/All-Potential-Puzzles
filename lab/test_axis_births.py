"""Replay the induced graph, two static charges and actual path costs."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, pairwise, product
from math import comb, isqrt
import unittest

if __package__:
    from .axis_births import bouquet, build, disjoint
    from .axis_graph import axes
else:
    from axis_births import bouquet, build, disjoint
    from axis_graph import axes


def components(visible, pairs, marks):
    """Component station labels and number of independent cycles."""
    groups = {i: i for i in visible}
    active = [(i, j) for i, j in pairs if i in groups and j in groups]
    for i, j in active:
        old, new = groups[i], groups[j]
        groups = {a: new if c == old else c for a, c in groups.items()}
    out = []
    for group in set(groups.values()):
        labels = sorted(i for i, j in marks.items() if groups.get(j) == group)
        rank = 1-sum(c == group for c in groups.values())+sum(groups[i] == group for i, j in active)
        out.append((labels, rank))
    return sorted(out)


class BirthTests(unittest.TestCase):
    def check(self, births, links):
        board, marks = build(births, links)
        self.assertLessEqual(board.n, 3*len(births)+len(links))
        self.assertEqual(set(board.limits), {0, *births, *(t for _, _, t in links)})
        self.assertEqual(len({cost[1:] for cost in board.limits.values()}), 1)
        cost = board.limits[0]
        caps = [(x-y)/2 for x, y in zip(cost[1:], board.offsets)]
        # Derive affordable pairs directly. Every edge must cross the half-budget
        # partition on the first row, which rules out all higher supports.
        pairs = []
        for i, j in combinations(range(board.n), 2):
            if all(r[i]+r[j] <= c for r, c in zip(board.rows, caps)):
                pairs.append((i, j))
                self.assertNotEqual(board.rows[0][i] > F(1, 2), board.rows[0][j] > F(1, 2))
        self.assertEqual(sorted(board.edges), pairs)
        self.assertTrue(all(max(r) <= 1 for r in board.rows))
        levels = list(board.limits)
        for t in levels:
            threshold = board.n*board.m-board.limits[t][0]/2
            active = {i for i, w in enumerate(board.widths) if w >= threshold}
            self.assertEqual(active, {i for i, b in enumerate(board.births) if b <= t})
            dormant = set(range(board.n))-active
            largest = max([0]+[board.widths[i] for i in dormant]+[
                board.widths[i]+board.widths[j] for i, j in pairs if i in dormant and j in dormant])
            self.assertLessEqual(largest+F(board.n, board.rate)+board.margin/2, threshold)
            self.assertTrue(all(board.widths[i] >= threshold+board.margin/2 for i in active))
            stations = [i for i, b in enumerate(births) if b <= t]
            opened = [(a, b) for a, b, btime in links if btime <= t]
            self.assertEqual(components(stations, opened, {v: v for v in stations}),
                             components(active, pairs, marks))
        return board

    def test_small_filtrations(self):
        possible = list(combinations_with_replacement(range(3), 2))
        for births in product(range(3), repeat=3):
            choices = [[None, *range(max(births[i], births[j]), 3)] for i, j in possible]
            for times in product(*choices):
                links = [(i, j, t) for (i, j), t in zip(possible, times) if t is not None]
                self.check(births, links)

    def test_openings(self):
        for n in range(1, 10):
            tree = self.check([0]*n, [(j-1, j, j) for j in range(1, n)])
            self.assertEqual(tree.n, 2*n-1)
            self.assertEqual(tree.units[0], n)
            circles = self.check(list(range(1, n+1)), [(j, j, j+1) for j in range(n)])
            self.assertEqual(circles.units[0], 2**(n+1)-1)
        self.assertEqual(self.check([0, 1], [(0, 1, 1), (0, 1, 1)]).n, 4)
        self.check([0, 0], [(0, 1, 1)]*63+[(1, 0, 2)]*17+[(0, 0, 3)])
        with self.assertRaises(ValueError):
            build([1, 3], [(0, 1, 2)])
        with self.assertRaises(ValueError):
            build([-1], [])

    def test_bouquets(self):
        for count in range(1, 90):
            fan = self.check([0], [(0, 0, 2)]*count)
            self.assertEqual(fan.n, 3+isqrt(4*count-1))
            board = bouquet(count, time=2)
            n = board.n
            self.assertLess(comb(n-2, 2), count)
            self.assertLessEqual(count, comb(n-1, 2))
            self.assertEqual(len(board.edges)-n+1, count)
            self.assertGreater(3*min(board.rows[0]), (board.limits[2][1]-board.offsets[0])/2)
            self.assertTrue(all(w < F(1, 2) for w in board.widths[1:]))

    def test_geometry(self):
        board = self.check([1, 3, 2], [(0, 0, 1), (1, 1, 3), (1, 2, 4), (0, 2, 5)])
        self.assertEqual((board.n, len(list(board.cells())), board.margin), (11, 132, F(1, 42)))
        for face in [(i,) for i in range(board.n)]+list(board.edges):
            u = [w/len(face) if i in face else 0 for i, w in enumerate(board.widths)]
            path = board.canonical(u)
            self.assertTrue(board.contains(path))
            values = tuple(sum(abs(a-b) for a, b in pairwise(col)) for col in zip(*axes(path)))
            self.assertEqual(board.bill(path), values)
            for t, caps in board.limits.items():
                eligible = all(board.births[i] <= t for i in face)
                if eligible:
                    self.assertTrue(all(x+board.margin <= y for x, y in zip(values, caps)))
        # Also hit an unsaturated sloped slot, well below the old smoothing scale.
        u = [F(1, 2*board.rate)]*board.n
        path = board.canonical(u)
        self.assertTrue(board.contains(path))
        self.assertEqual(board.bill(path), board.caps(sum(u), [sum(r)/2 for r in board.rows]))

    def test_shared_decoder(self):
        board, _ = build([1, 2], [(0, 1, 3)])
        delta = F(1, board.rate)
        grid = [[0, delta/2, delta, 2*delta, w/3, w/2, w] for w in board.widths]
        caps = [(x-y)/2 for x, y in zip(board.limits[0][1:], board.offsets)]
        for u in product(*grid):
            charges = [sum(a*min(1, v*board.rate) for a, v in zip(row, u)) for row in board.rows]
            if any(x > c for x, c in zip(charges, caps)):
                continue
            for t, budget in board.limits.items():
                threshold = board.n*board.m-budget[0]/2
                if sum(u) <= threshold-board.margin/2:
                    continue
                result = board.decode(u)
                self.assertEqual(sum(result), 1)
                for i, mass in enumerate(result):
                    if mass:
                        self.assertGreater(u[i], delta)
                        self.assertLessEqual(board.births[i], t)
                self.assertGreater(sum(v*w for v, w in zip(result, board.widths)),
                                   threshold+board.margin/2)

    def test_disjoint(self):
        for counts in [(1,)*6, (3,), (5, 2, 15), (9, 3, 17, 24), (200, 49, 100)]:
            births = list(range(1, len(counts)+1))
            board, marks = disjoint(counts, births)
            costs = [[int(board.scale*w) for w in row] for row in board.rows]
            pairs = [(i, j) for i, j in combinations(range(board.n), 2)
                     if all(r[i]+r[j] <= board.scale for r in costs)]
            self.assertEqual(sorted(board.edges), pairs)
            for t in board.limits:
                stages = {i for i, b in enumerate(board.births) if b <= t}
                self.assertEqual(components(stages, pairs, marks), [([j], counts[j]) for j in range(t)])
            small = [next(v for v in range(3, b+4) if comb(v-1, 2) >= b) for b in counts]
            fans = [next(v for v in range(4, b+5) if (v-2)**2 >= 4*b) for b in counts]
            self.assertEqual(board.n, sum(fans)-max(f-s for f, s in zip(fans, small)))


if __name__ == '__main__':
    unittest.main()
