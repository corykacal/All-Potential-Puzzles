"""Checks for long_plays.md. Everything is recomputed from the forbidden pairs."""
import random
import unittest
from itertools import combinations, product

from long_plays import (branches, chain, comb, contacts, flood, legal, longest, machine,
                        neighbours, rings, witnesses)


def degree(m, pose):
    return sum(1 for _ in neighbours(*m, pose))


class LongPlays(unittest.TestCase):
    def test_rings_are_one_track(self):
        for n in range(1, 8):
            m = rings(n)
            every = [p for p in product(range(3), repeat=n) if legal(m[1], p)]
            found = flood(*m, (0,) * n)
            self.assertEqual(len(every), 2 ** (n + 1) - 1)
            self.assertEqual(set(every), set(found))
            self.assertEqual(sorted(found.values()), list(range(len(every))))
            self.assertEqual(found[(0,) * (n - 1) + (2,)], 2 * (2 ** n - 1))
            self.assertLessEqual(max(degree(m, p) for p in every), 2)
            self.assertEqual(sum(map(len, m[1].values())), n * (n - 1))

    def test_chain_is_one_track(self):
        for n in range(1, 7):
            m = chain(n)
            every = [p for p in product(range(5), repeat=n) if legal(m[1], p)]
            found = flood(*m, (0,) * n)
            self.assertEqual(len(every), 2 ** (n + 2) - 3)
            self.assertEqual(sorted(found.values()), list(range(len(every))))
            self.assertEqual(found[(0,) * (n - 1) + (4,)], 4 * (2 ** n - 1))
            self.assertEqual(set(m[1]), {(i, i + 1) for i in range(n - 1)})

    def test_witnesses(self):
        for n in range(2, 8):
            m = witnesses(n)
            bars = len(m[0])
            self.assertEqual(bars, 2 * n - 2)
            self.assertLessEqual(max(contacts(*m)), 4)
            start = (0,) * bars
            goal = (0,) * (n - 1) + (2,) + (0,) * (n - 2)
            self.assertEqual(flood(*m, start)[goal], 3 * 2 ** n - 2 * n - 2)

    def test_dead_ends(self):
        for n in range(2, 8):
            m = comb(n)
            start, goal = (0,) * n, (0,) * (n - 2) + (2, 0)
            found = flood(*m, start)
            self.assertEqual(found[goal], 2 * (2 ** (n - 1) - 1))
            self.assertEqual(len(found), 2 ** n - 1 + 2 ** n)
            edges = sum(degree(m, p) for p in found) // 2
            self.assertEqual(edges, len(found) - 1)
            ends = [p for p in found if degree(m, p) == 1]
            self.assertEqual(sum(p[-1] == 2 for p in ends), 2 ** (n - 1))
        n = 4
        track = flood(*rings(n), (0,) * n)
        doors = [p for p, d in track.items() if d in (7, 11, 18)]
        m = branches(n, doors)
        found = flood(*m, (0,) * (n + 3))
        self.assertEqual(len(found), 4 * len(track) + 3)
        self.assertEqual(sum(degree(m, p) for p in found) // 2, len(found) - 1)
        self.assertEqual(found[(0,) * (n - 1) + (2, 0, 0, 0)], 2 * (2 ** n - 1))

    def test_small_records(self):
        self.assertEqual([longest(n)[0] for n in (1, 2, 3)], [2, 6, 14])
        self.assertEqual([longest(2, k)[0] for k in (2, 3, 4, 5)], [2, 6, 10, 16])
        self.assertEqual([longest(n, 2)[0] for n in (1, 2, 3, 4)], [1, 2, 3, 4])

    def test_bounds_on_random_machines(self):
        rng = random.Random(5)
        for _ in range(150):
            n, k = rng.choice([(3, 3), (4, 3), (3, 4), (5, 2)])
            thin = rng.uniform(0.05, 0.4)
            bad = {}
            m = machine([k] * n, lambda i, a, j, b:
                        bad.setdefault((min((i, a), (j, b)), max((i, a), (j, b))),
                                       rng.random() < thin) is False)
            every = {p for p in product(range(k), repeat=n) if legal(m[1], p)}
            left = set(every)
            while left:
                region = set(flood(*m, min(left)))
                left -= region
                far = max(max(flood(*m, p).values()) for p in rng.sample(sorted(region), min(6, len(region))))
                if k == 2:
                    self.assertLessEqual(far, n)
                if k == 3:
                    self.assertLessEqual(far, 2 * (2 ** n - 1))
                self.assertLessEqual(far, 3 * (k * (k - 1)) ** (n / 2))
                # a region cut by a box that limits a bar has at most (k-1)^n pieces
                for _ in range(4):
                    box = [set(rng.sample(range(k), rng.randint(1, k))) for _ in range(n)]
                    cut = {p for p in region if all(a in b for a, b in zip(p, box))}
                    pieces = 0
                    while cut:
                        pieces += 1
                        stack = [cut.pop()]
                        while stack:
                            for q in neighbours(*m, stack.pop()):
                                if q in cut:
                                    cut.remove(q)
                                    stack.append(q)
                    self.assertLessEqual(pieces, (k - 1) ** n)

    def test_pair_cases(self):
        """The finite list in the proof that the growth rate for three places is at most 2.31."""
        cells = list(product(range(3), repeat=2))

        def near(a, b):
            return abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1

        def parts(some):
            left, count = set(some), 0
            while left:
                count += 1
                stack = [left.pop()]
                while stack:
                    x = stack.pop()
                    for y in [y for y in left if near(x, y)]:
                        left.remove(y)
                        stack.append(y)
            return count

        rows = [s for k in (1, 2, 3) for s in combinations(range(3), k)]
        seen = set()
        for bits in range(1, 512):
            used = [c for t, c in enumerate(cells) if bits >> t & 1]
            if parts(used) != 1:
                continue
            for a, b in product(rows, rows):
                closed = [c for c in used if c[0] in a and c[1] in b]
                if any(sum(c[0] == v for c in used) < 3 and sum(c[1] == u for c in used) < 3
                       for v, u in closed):
                    self.assertLessEqual(len(used), 7)
                    rest = [c for c in used if c not in closed
                            and not any(near(c, d) for d in closed)]
                    seen.add((parts(closed), len(rest)))
        top = {s for s in seen if not any(t != s and t[0] >= s[0] and t[1] >= s[1] for t in seen)}
        self.assertEqual(top, {(1, 5), (2, 3), (3, 1)})
        x = 2.31
        self.assertTrue(all(c * x + 2 * r < x ** 3 for c, r in seen | {(0, 6)}))


if __name__ == "__main__":
    unittest.main()
