"""Verify the motion atlas by reconstructing cells and shortest paths from legal sets."""
from itertools import combinations
from collections import Counter, deque
import unittest

if __package__:
    from . import face_atlas as atlas
else:
    import face_atlas as atlas


def rank(columns):
    pivots = {}
    for c in columns:
        while c:
            top = c.bit_length()
            if top not in pivots:
                pivots[top] = c
                break
            c ^= pivots[top]
    return len(pivots)


def betti(cells):
    # Every allowable deletion gives a boundary facet, in both a simplicial
    # complex and the mixed slice's products of simplices. Work over F_2.
    first = min(map(len, cells))
    last = max(map(len, cells))
    prev = {}
    counts, ranks = [], []
    for size in range(first, last+1):
        row = {x: i for i, x in enumerate(f for f in cells if len(f) == size)}
        counts.append(len(row))
        ranks.append(rank(sum(1 << prev[y] for y in (x - {v} for v in x) if y in prev)
                          for x in row))
        prev = row
    ranks.append(0)
    result = [n - ranks[i] - ranks[i+1] for i, n in enumerate(counts)]
    while result and result[-1] == 0:
        result.pop()
    return tuple(result)


def slice_cells(legal, u, v):
    a, b = set(u), set(v)
    return {f for f in legal if f <= a | b and f & a and f & b}


def ref_routes(legal, start, goal):
    root, target = frozenset(start), frozenset(goal)
    dist, count = {root: 0}, Counter({root: 1})
    queue = deque([root])
    keys = set().union(*legal)
    while queue:
        here = queue.popleft()
        for k in keys:
            there = here ^ {k}
            if not there or there not in legal:
                continue
            if there not in dist:
                dist[there] = dist[here] + 1
                queue.append(there)
            if dist[there] == dist[here] + 1:
                count[there] += count[here]
    return dist[target], count[target]


def decode(model):
    bad = list(map(frozenset, model["forbidden"]))
    # Compare only candidates extending a previously legal prefix.
    levels = {frozenset()}
    restrictions = {}
    for f in bad:
        restrictions.setdefault(max(f), []).append(f)
    for key in range(1, model["vertices"] + 1):
        levels |= {f | {key} for f in levels
                   if not any(t - {key} <= f for t in restrictions.get(key, []))}
    return levels


class AtlasTests(unittest.TestCase):
    def test_equal_counts_different_topologies(self):
        groups, generators = atlas.build(atlas.EXAMPLE)
        legal = atlas.faces(generators)
        self.assertEqual(len(legal)-1, 1951)
        self.assertEqual(betti(legal - {frozenset()}), (1,))
        self.assertTrue(all(frozenset(p) in legal for p in combinations(range(1, 22), 2)))
        for t, (a, b) in enumerate(combinations(groups.values(), 2)):
            result = ref_routes(legal, a, b)
            self.assertEqual(result, (14, 109900800))
            self.assertEqual(atlas.count_orders(legal, a, b), result[1])
            self.assertEqual(betti(slice_cells(legal, a, b)), [(1,), (2, 1), (3, 2)][t])

    def test_change_only_global_topology(self):
        pairs = list(combinations(range(1, 5), 2))
        examples = ([[1], [2]], [[1, 2]], [[1, 2], [2, 3], [1, 3]],
                    [[1, 2, 3]], [[2], [1, 3]], [[3]])
        tasks = [[a, b, rows] for (a, b), rows in zip(pairs, examples)]
        sphere = [list(f) for f in combinations(range(1, 5), 3)]
        intervals = []
        for anchors, expect in ((sphere, (1, 0, 1)), ([[1, 2, 3, 4]], (1,))):
            data = dict(anchors=anchors, size=4, missions=tasks)
            blocks, facets = atlas.build(data)
            full = atlas.faces(facets)
            self.assertEqual(betti(full - {frozenset()}), expect)
            view = []
            for i, j, req in tasks:
                cells = slice_cells(full, blocks[i], blocks[j])
                self.assertEqual(betti(cells), betti(atlas.faces(req) - {frozenset()}))
                view.append(cells)
            intervals.append(view)
        self.assertEqual(*intervals)

    def test_bank(self):
        rules = atlas.generate(atlas.EXAMPLE, "rules")
        self.assertEqual(decode(rules), atlas.faces(atlas.build(atlas.EXAMPLE)[1]))
        for pair in ((1, 2), (3, 1), (2, 3)):
            moves = atlas.generate(atlas.EXAMPLE, "moves", pair)["moves"]
            expected = atlas.generate(atlas.EXAMPLE, "rules", pair)["route"]
            trace = [set(expected[0])]
            for m in moves:
                if m.get("bar", 22) <= 21:
                    trace.append(trace[-1] ^ {m["bar"]})
            self.assertEqual(trace, list(map(set, expected)))

    def test_reject_missing_data(self):
        for change in (dict(anchors=[[1, 2], [2, 3], [1, 3]]),
                       dict(missions=atlas.EXAMPLE["missions"][1:]), dict(size=6)):
            with self.assertRaises(ValueError):
                atlas.build({**atlas.EXAMPLE, **change})


if __name__ == "__main__":
    unittest.main()
