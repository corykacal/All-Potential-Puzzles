"""Cross-check the unmarked diagrams using the actual binary handle settings."""
from collections import Counter
from itertools import combinations, permutations, product
import unittest

if __package__:
    from .return_words import components, distances, price
    from .unmarked_words import (autocorrelation, births, canonical, compact_grid, copies,
                                 first_difference, grid, hidden_pairs, ring)
else:
    from return_words import components, distances, price
    from unmarked_words import (autocorrelation, births, canonical, compact_grid, copies,
                                first_difference, grid, hidden_pairs, ring)


def table(settings):
    return distances(settings, [[1]*len(settings[0])])


def records(marks):
    d = table(ring(8, marks))
    out = Counter()
    for n in (1, 3, 5):
        for w in product(range(1, 9), repeat=n):
            if any(i == j for i, j in zip(w, w[1:])):
                continue
            offsets = tuple((i-w[0]) % 8 for i in w)
            out[offsets, d[0][w[0]], d[0][w[-1]], price(w, [1], d)] += 1
    return out


class UnmarkedTests(unittest.TestCase):
    def test_hidden_origins(self):
        a, b = (0, 1, 2, 5), (0, 1, 3, 4)
        self.assertNotEqual(canonical(8, a), canonical(8, b))
        self.assertEqual(autocorrelation(8, a), (4, 2, 1, 2, 2, 2, 1, 2))
        self.assertEqual(records(a), records(b))
        for marks, expected in [(a, 2), (b, 0)]:
            s = ring(8, marks)
            d = table(s)
            costs = Counter()
            wins = 0
            for w in components([1], d, [33]):
                costs[price(w, [1], d)[0]] += 1
                if len(set(w)) == len(w) == 3 and price(w, [1], d) == (23,) and d[0][w[1]] == (5,):
                    wins += 1
            self.assertEqual(costs, births(s, 33))
            self.assertEqual(wins, expected)

    def test_first_difference(self):
        # Test every equal-size pair of dihedral representatives against a
        # dynamic program using the physical switches instead of graph moments.
        for n in range(3, 11):
            for size in range(n+1):
                profiles = {a: births(ring(n, a), 3+2*(size+1)+5*n+7)
                            for a in combinations(range(n), size) if canonical(n, a) == a}
                for a, b in combinations(profiles, 2):
                    f, g = profiles[a], profiles[b]
                    expected = next(((i, f.get(i, 0)-g.get(i, 0))
                                     for i in sorted(f.keys() | g.keys()) if f.get(i) != g.get(i)), None)
                    self.assertEqual(first_difference(n, a, b), expected)
                    self.assertEqual(expected is None, autocorrelation(n, a) == autocorrelation(n, b))
        self.assertEqual([len(list(hidden_pairs(n))) for n in range(3, 11)], [0]*5+[1, 0, 3])
        self.assertEqual(first_difference(8, (0, 1, 2, 3), (0, 1, 2, 4)), (25, -4))

    def test_nine_crossings(self):
        self.assertEqual(births(grid(True), 99), births(grid(False), 99))
        for rook, count in [(True, 192), (False, 0)]:
            settings = grid(rook)
            self.assertEqual(len(settings[0]), 24 if rook else 16)
            self.assertEqual(set(map(sum, settings)), {3})
            d = table(settings)
            adj = {i: {j for j in range(1, 17) if d[i][j] == (4,)} for i in range(1, 17)}
            self.assertEqual({len(row) for row in adj.values()}, {6})
            self.assertEqual({len(adj[i] & adj[j]) for i, j in combinations(adj, 2)}, {2})
            wins = 0
            for a, b, c, e in permutations(adj, 4):
                if price((a, b, c, e, a, c, b, e, a), [1], d) == (49,):
                    wins += 1
            self.assertEqual(wins, count)

    def test_handle_reversal(self):
        for half, size in [(False, 16), (True, 15)]:
            settings = compact_grid(half)
            self.assertEqual({len(row) for row in settings}, {size})
            self.assertEqual(table(settings), table(grid(True)))
            self.assertEqual(table(copies(settings, 2)), table(copies(grid(True), 2)))
        self.assertEqual(births(copies(grid(True), 2), 49), births(copies(grid(False), 2), 49))

    def test_row_cliques(self):
        # Exhaust the edge partitions of a row subject to the two-handle cap.
        cells = range(4)
        blocks = [set(q) for size in range(2, 5) for q in combinations(cells, size)]
        valid = []
        for n in range(1, 5):
            for family in combinations(blocks, n):
                if any(sum(i in q for q in family) > 2 for i in cells):
                    continue
                if all(sum(i in q and j in q for q in family) == 1 for i, j in combinations(cells, 2)):
                    valid.append(family)
        self.assertEqual(valid, [(set(cells),)])


if __name__ == '__main__':
    unittest.main()
