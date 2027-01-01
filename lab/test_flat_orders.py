"""Independent checks by exact order search, basis search and boundary drawings."""
from itertools import combinations, permutations
from collections import Counter
import unittest

if __package__:
    from .flat_orders import (coordinates, basis_orders, forest_orders, embeds,
                              direct_orders, polygon, mergers)
    from .filtration import parse
    from .face_meters import graded
else:
    from flat_orders import (coordinates, basis_orders, forest_orders, embeds,
                             direct_orders, polygon, mergers)
    from filtration import parse
    from face_meters import graded


def subsets(values):
    for mask in range(1 << len(values)):
        yield tuple(v for i, v in enumerate(values) if mask >> i & 1)


def noncrossing(edges):
    return all(not (a < c < b < d or c < a < d < b)
               for (a, b), (c, d) in combinations(edges, 2))


def circular(n, edges):
    for order in permutations(range(1, n)):
        index = {v: i for i, v in enumerate((0,)+order)}
        if noncrossing([sorted((index[a], index[b])) for a, b in edges]):
            return True
    return False


class FlatOrders(unittest.TestCase):
    def test_all_order_dimensions_through_rank_three(self):
        counts = Counter()
        for vectors in subsets(tuple(range(1, 8))):
            if not vectors:
                continue
            d = len(coordinates(vectors)).bit_length()-1
            witness = direct_orders(vectors)
            self.assertTrue(embeds(vectors, witness))
            for solve in (basis_orders, forest_orders):
                orders = solve(vectors)
                self.assertEqual(orders is not None, len(witness) == d)
                if orders:
                    self.assertTrue(embeds(vectors, orders))
            counts[d, len(witness)] += 1
        self.assertEqual(counts, {(1, 1): 7, (2, 2): 28, (3, 3): 84, (3, 4): 8})

    def test_all_based_sets_through_rank_four(self):
        counts = Counter()
        for d in range(1, 5):
            basis = tuple(1 << i for i in range(d))
            rest = tuple(i for i in range(1, 1 << d) if i not in basis)
            for extra in subsets(rest):
                vectors = basis+extra
                orders = forest_orders(vectors)
                self.assertEqual(orders is not None, basis_orders(vectors) is not None)
                if orders:
                    self.assertTrue(embeds(vectors, orders))
                    edges = polygon(vectors)
                    self.assertTrue(noncrossing(list(edges.values())))
                    self.assertEqual(len(set(edges.values())), len(vectors))
                counts[d] += 1
        self.assertEqual(counts, {1: 1, 2: 2, 3: 16, 4: 2048})

    def test_simple_graphs(self):
        for n in range(2, 6):
            for edges in subsets(tuple(combinations(range(n), 2))):
                if not edges:
                    self.assertTrue(circular(n, edges))
                    continue
                cols = [(1 << a) | (1 << b) for a, b in edges]
                self.assertEqual(forest_orders(cols) is not None, circular(n, edges), edges)

    def test_merger_machine(self):
        for edges, count in (([3, 6, 12, 9, 5], 3), ([3, 6, 12, 9, 5, 10], 4)):
            orders = forest_orders(edges) or direct_orders(edges)
            self.assertEqual(len(orders), count)
            data = mergers(4, edges, orders)
            levels, arrows = parse(data)
            board, caps = graded(data)
            for e in edges:
                g = tuple(len(row)-row.index(e) for row in orders)
                self.assertEqual(len(levels[g]), 3)
                a = arrows[(0,)*count, g]
                for i, j in combinations(range(4), 2):
                    self.assertEqual(a[i] == a[j], e == (1 << i)+(1 << j))
            for x in caps:
                for y in caps:
                    self.assertEqual((x, y) in arrows, all(a <= b for a, b in zip(caps[x], caps[y])))
            self.assertEqual(len(set(c[:-count] for c in caps.values())), 1)
            self.assertEqual(len(board.groups)+2, len(next(iter(caps.values()))))

    def test_circuits_and_obstructions(self):
        basis = [1 << i for i in range(40)]
        self.assertEqual(len(forest_orders(basis+[(1 << i)-1 for i in range(2, 41)])), 40)
        self.assertIsNone(forest_orders(basis+[3, 5, 9]))
        for case in [[], [0], [1, -1]]:
            with self.assertRaises(ValueError):
                forest_orders(case)


if __name__ == "__main__":
    unittest.main()
