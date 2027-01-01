"""Cross-check price minimization with independent orders and physical partitions."""
from itertools import permutations, product
from collections import Counter
import unittest

if __package__:
    from .merge_prices import prices, diagram, standard
    from .filtration import compile_board, below
else:
    from merge_prices import prices, diagram, standard
    from filtration import compile_board, below


def check_board(data, grades):
    board = compile_board(diagram(data, grades))
    rows = board['controls']
    probes = {row['face'][0]: i for i, row in enumerate(rows) if row['grade'] == tuple(grades[0])}
    for b, partition in zip(grades, data['partitions']):
        # A simultaneous gate pair makes a legal continuous edge.
        comp = {i: i for i, row in enumerate(rows) if below(row['grade'], b)}
        for i, j in board['allowed_pairs']:
            if i in comp and j in comp and comp[i] != comp[j]:
                a, c = comp[i], comp[j]
                comp = {k: a if v == c else v for k, v in comp.items()}
        for i, j in product(probes, repeat=2):
            if (comp[probes[i]] == comp[probes[j]]) != (partition[i] == partition[j]):
                return False
    return True


def two_orders(data):
    """Test two axes by direct pair comparisons without the cover algorithm."""
    partitions = data['partitions']
    n = len(partitions)
    def pairs(p):
        return {(i, j) for i in range(len(p)) for j in range(i) if p[i] == p[j]}
    groups = list(map(pairs, partitions))
    bad = {(i, j) for i, j in product(range(n), repeat=2) if groups[i]-groups[j]}
    patterns = set()
    for perm in permutations(range(1, n)):
        rank = (0,) + perm
        if all(rank[i] < rank[j] for i, j in data['required']):
            patterns.add(frozenset((i, j) for i, j in bad if rank[i] < rank[j]))
    return any(a.isdisjoint(b) for a in patterns for b in patterns)


class MergePrices(unittest.TestCase):
    def test_requirements(self):
        template = standard(3)
        counts = Counter()
        for flags in product((0, 1), repeat=6):
            data = dict(template, required=[e for x, e in zip(flags, template['required']) if x])
            g = prices(data)
            count = len(g[0])
            self.assertEqual(count, 2 if two_orders(data) else 3)
            self.assertTrue(check_board(data, g))
            counts[count] += 1
        self.assertEqual(counts, {2: 63, 3: 1})

    def test_printed_orders(self):
        data = standard(3)
        data['required'].remove([1, 5])
        orders = [[0, 1, 2, 6, 3, 4, 5], [0, 3, 5, 2, 4, 1, 6]]
        grades = [[order.index(i) for order in orders] for i in range(7)]
        self.assertTrue(all(below(grades[a], grades[b]) for a, b in data['required']))
        self.assertTrue(check_board(data, grades))

    def test_standard(self):
        for n in (3, 4):
            data = standard(n)
            grades = prices(data)
            self.assertEqual(len(grades[0]), n)
            self.assertTrue(check_board(data, grades))
            binary = [[0]*n] + [[int(x == i) for x in range(n)] for i in range(n)]
            binary += [[int(x != i) for x in range(n)] for i in range(n)]
            self.assertTrue(check_board(data, binary))

    def test_equal_stages_and_invalid_transitions(self):
        data = {'partitions': [[0, 1], [0, 0], [1, 1]]}
        self.assertEqual(len(prices(data)[0]), 1)
        for arcs in ([[1, 0]], [[1, 2], [2, 1]]):
            with self.assertRaises(ValueError):
                prices(dict(data, required=arcs))


if __name__ == '__main__':
    unittest.main()
