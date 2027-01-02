import random
import unittest

from kept_features import UNIT, canon, dist, factors, hanoi, prod_all, product, reach, rings, river

SWITCH = canon([[1], [0]], [0, 1], 0)


def small_types(n):
    """Fair types of two-way puzzles with n positions in the smallest form and no idle moves."""
    out = set()
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for k, (i, j) in enumerate(pairs):
            if mask >> k & 1:
                adj[i].add(j)
                adj[j].add(i)
        if len(reach(adj, 0)) < n:
            continue
        for g in range(1, n):
            goal = [int(i < g) for i in range(n)]
            if len(canon(adj, goal, 0)[0]) == n:
                out |= {canon(adj, goal, r) for r in range(n)}
    return sorted(out)


class KeptFeatures(unittest.TestCase):
    def test_parts_give_the_puzzle_back(self):
        types = [t for n in (2, 3, 4) for t in small_types(n)]
        self.assertEqual(len(types), 36)
        parts = {t: factors(t) for t in types}
        for t, f in parts.items():
            self.assertEqual(prod_all(f), t)
            self.assertTrue(all(factors(q) == [q] for q in f))
        rng = random.Random(1)
        for _ in range(500):
            a, b = rng.choice(types), rng.choice(types)
            self.assertEqual(factors(product(a, b)), sorted(parts[a] + parts[b]))

    def test_rings_are_switches(self):
        for n in range(1, 6):
            t, size = rings(n)
            f = factors(t)
            self.assertEqual(len(f), 2 ** n - 1)
            self.assertTrue(all(len(q[0]) == 2 for q in f))
            self.assertEqual(sum(dist(q) for q in f), dist(t))

    def test_hanoi_is_prime(self):
        for n in range(1, 5):
            t, size = hanoi(n)
            self.assertEqual(factors(t), [t])
            self.assertEqual(dist(t), 2 ** n - 1)

    def test_river_is_seven_switches(self):
        self.assertEqual(factors(river()[0]), [SWITCH] * 7)

    def test_dead_end_spoils_uniqueness(self):
        # a solved light with a button that breaks it for good
        fuse = canon([[1], []], [1, 0], 0)
        one = product(SWITCH, fuse)
        self.assertEqual(product(one, fuse), one)
        self.assertNotEqual(one, SWITCH)
        self.assertNotEqual(product(fuse, fuse), fuse)
        self.assertIsNone(factors(one))

    def test_triangle_and_path(self):
        triangle = canon([[1, 2], [0, 2], [0, 1]], [0, 0, 1], 0)
        path = canon([[1], [0, 2], [1, 3], [2]], [1, 0, 0, 1], 1)
        self.assertEqual(triangle, path)


if __name__ == "__main__":
    unittest.main()
