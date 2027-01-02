"""Tests for lab/exchange_rates.py. Run with: python3 -B -m unittest lab/test_exchange_rates.py"""
import os
import random
import sys
import unittest
from itertools import combinations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exchange_rates import *


def small_graphs(n):
    """All connected graphs on the positions 0 to n - 1."""
    pairs = list(combinations(range(n), 2))
    for bits in product((0, 1), repeat=len(pairs)):
        g = {p: [] for p in range(n)}
        for (p, q), b in zip(pairs, bits):
            if b:
                g[p].append(q)
                g[q].append(p)
        if all(g.values()) and strongly_connected(g):
            yield g


class Buttons(unittest.TestCase):
    def test_all_small_graphs(self):
        for n in range(2, 6):
            for g in small_graphs(n):
                moves, k = sum(map(len, g.values())), width(g)
                box, read = walker(g)
                self.assertTrue(fair(box, read, g) and len(box) == k and len(read) == moves)
                box, read = knobs(g)
                self.assertTrue(fair(box, read, g, True))
                self.assertEqual((len(box), len(read)), ((k + 1) // 2, moves))
                box, read = own_undo(g)
                self.assertTrue(fair(box, read, g) and len(box) == k)
                self.assertTrue(all(f[f[x]] == x for f in box for x in range(len(f))))

    def test_one_way(self):
        rng = random.Random(5)
        for n in range(2, 7):
            for k in (2, 3, 4):
                for _ in range(40):
                    g = random_digraph(n, k, rng)
                    box, read = undoable(g)
                    self.assertTrue(fair(box, read, g))
                    self.assertEqual(len(box), width(g))

    def test_price_of_a_reset(self):
        for n in range(1, 9):
            box, read = ring_of_discs(n)
            self.assertTrue(fair(box, read, ladder(n)))
            self.assertEqual(sum(weights(ladder(n), 2).values()), 2 ** n)
        self.assertEqual(least_box(ladder(1), 2, 3), 2)
        self.assertEqual(least_box(ladder(2), 2, 5), 4)
        self.assertEqual(least_box({0: [1], 1: [0, 1]}, 2, 4), 3)

    def test_worst_weight(self):
        for n, worst in ((2, 3), (3, 9), (4, 23)):
            sets = [c for r in (1, 2) for c in combinations(range(n), r)]
            best = 0
            for choice in product(sets, repeat=n):
                g = {p: list(c) for p, c in enumerate(choice)}
                if strongly_connected(g):
                    best = max(best, sum(weights(g, 2).values()))
            self.assertEqual(best, worst)
            self.assertLessEqual(best, n * 2 ** (n - 1))


class Rules(unittest.TestCase):
    def test_machines(self):
        rng = random.Random(3)
        for n in range(2, 8):
            for w in (3, 4, 5, 6):
                for _ in range(3):
                    good, _, _ = plays(random_graph(n, rng, rng.randrange(4)), w, False)
                    self.assertTrue(good)
        for n in range(2, 6):
            for w in (3, 4):
                good, _, _ = plays(random_graph(n, rng, rng.randrange(3)), w, True)
                self.assertTrue(good)

    def test_every_graph_on_four_positions(self):
        for g in small_graphs(4):
            self.assertTrue(plays(g, 3, False)[0])


class Gaps(unittest.TestCase):
    def test_free_switches(self):
        for k in range(1, 5):
            for n in (3, 5, 6):
                self.assertIsNone(free_switches(ring(n), k))
        self.assertIsNotNone(free_switches(ring(4), 2))
        self.assertIsNotNone(free_switches(star(3), 4))
        self.assertIsNotNone(free_switches(star(4), 4))
        for n in range(3, 6):
            self.assertIsNone(free_switches(path(n), n - 2))
            self.assertIsNotNone(free_switches(path(n), n - 1))

    def test_door_switches(self):
        for n in range(2, 6):
            for g in small_graphs(n):
                legal, good = door_switches(g, 0)
                self.assertTrue(good and set(legal.values()) == set(g))

    def test_two_dials(self):
        rng = random.Random(4)
        for n in range(2, 12):
            for _ in range(20):
                children = {}
                for c in range(1, n):
                    children.setdefault(rng.randrange(c), []).append(c)
                graph = {p: list(children.get(p, [])) for p in range(n)}
                for p in children:
                    for c in children[p]:
                        graph[c].append(p)
                table = two_dials(children)
                self.assertTrue(map_plays(table, graph))
                self.assertLessEqual(len(table[0]), 2 * n + 1)

    def test_one_ring_with_trees(self):
        rng = random.Random(6)
        for m in range(3, 7):
            for _ in range(30):
                n = m + rng.randrange(6)
                owner, children = {i: i for i in range(m)}, {i: {} for i in range(m)}
                graph = {i: [(i + 1) % m, (i - 1) % m] for i in range(m)}
                for c in range(m, n):
                    p = rng.randrange(c)
                    owner[c] = owner[p]
                    children[owner[p]].setdefault(p, []).append(c)
                    graph[p].append(c)
                    graph[c] = [p]
                table = ring_map([(i, children[i]) for i in range(m)])
                self.assertTrue(map_plays(table, graph))

    def test_tilting(self):
        rng = random.Random(2)
        axes = [(1, 0), (-1, 0), (0, 1), (0, -1)]
        for _ in range(3000):
            board = {c for c in product(range(5), repeat=2) if rng.random() < 0.7}
            marbles = rng.sample(sorted(board), min(len(board), rng.randint(1, 5)))
            dx, dy = d = rng.choice(axes)
            a = tilt(board, marbles, d)
            b = tilt(board, a, (-dx, -dy))
            self.assertEqual(tilt(board, b, d), a)
            if a != tuple(marbles):
                self.assertNotEqual(b, a)

    def test_pegs(self):
        self.assertTrue(peg_tree({0: [1, 2], 1: [3, 4, 5], 2: [6], 6: [7, 8]}))
        self.assertTrue(peg_tree({0: [1], 1: [2], 2: [3]}))


if __name__ == "__main__":
    unittest.main()
