"""Check all 720 orders of the six edges on four stations."""
from fractions import Fraction as F
from itertools import combinations, permutations, pairwise
import unittest

if __package__:
    from .axis_graph import axes, build
else:
    from axis_graph import axes, build


def types(n, edges, marks):
    groups = list(range(n))
    for a, b in edges:
        old, new = groups[a], groups[b]
        groups = [new if x == old else x for x in groups]
    result = {}
    for x in set(groups):
        labels = tuple(i for i, j in marks.items() if groups[j] == x)
        result[tuple(sorted(labels))] = 1-groups.count(x)+sum(groups[a] == x for a, _ in edges)
    return result


class AxisGraph(unittest.TestCase):
    def check(self, n, links):
        model, caps, marks, gap = build(n, links)
        self.assertEqual(model.n, 3*n+len(links))
        self.assertEqual(len({cost[:-1] for cost in caps.values()}), 1)
        d = gap.denominator
        y, z = [[int(d*x) for x in r] for r in model.rows]
        for a in range(model.n):
            self.assertLessEqual(max(y[a], z[a]), d)
        pairs = [(a, b, z[a]+z[b]) for a, b in combinations(range(model.n), 2) if y[a]+y[b] <= d]
        self.assertEqual(len({edges[2] for edges in caps.values()}), len(caps))
        for t, budget in caps.items():
            k = d*(budget[-1]-model.offsets[-1])
            self.assertEqual(k % 2, 1)
            enabled = [(a, b) for a, b, w in pairs if 2*w < int(k)]
            self.assertTrue(all(a < 2*n <= b for a, b in enabled))
            before = [(a, b) for a, b, time in links if time <= t]
            self.assertEqual(types(n, before, dict(enumerate(range(n)))),
                             types(model.n, enabled, marks))

    def test_all_orders(self):
        for order in permutations(combinations(range(4), 2)):
            self.check(4, [(a, b, i) for i, (a, b) in enumerate(order, 1)])

    def test_split_cycles(self):
        self.check(7, [(1, 1, 0), (1, 1, 2), (3, 4, 0), (4, 3, 0), (0, 2, 1),
                       (5, 6, 2), (0, 1, 2), (5, 4, 2), (3, 3, 3)])
        self.check(1, [])
        with self.assertRaises(ValueError):
            build(2, [(2, 0, 0)])

    def test_axis_readings(self):
        model, caps, _, margin = build(2, [(0, 1, 1), (0, 1, 2)])
        counts = dict.fromkeys(caps, 0)
        for i, j in combinations(range(model.n), 2):
            u = [F(k in (i, j), 2) for k in range(model.n)]
            path = model.canonical(u)
            points = axes(path)
            readings = tuple(sum(abs(a-b) for a, b in pairwise(col)) for col in zip(*points))
            self.assertEqual(readings, model.bill(path))
            for t, cost in caps.items():
                self.assertTrue(all(abs(a-b) >= margin for a, b in zip(cost, readings)))
                counts[t] += all(a <= b for a, b in zip(readings, cost))
        self.assertEqual(counts, {0: 6, 1: 7, 2: 8})


if __name__ == '__main__':
    unittest.main()
