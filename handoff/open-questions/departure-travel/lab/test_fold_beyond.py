"""Checks for research/travel/fold_beyond.md. About fifteen seconds, standard library only."""
from math import acos, cos, pi
import random
import unittest

from lab import fold_beyond as fb


class FoldBeyond(unittest.TestCase):
    def test_least_drop_past_horizontal(self):
        rng = random.Random(1)
        for _ in range(60):
            lengths = [rng.uniform(0.05, 1) for _ in range(3)]
            b = rng.uniform(0.3, 3.1)
            size = 120
            grid = min(fb.drop(lengths, [b * i / size, b * j / size, b * (size - i - j) / size])
                       for i in range(size + 1) for j in range(size + 1 - i))
            exact = fb.least_drop(lengths, b)
            self.assertLessEqual(exact, grid + 1e-9)
            self.assertLess(grid - exact, 2e-3)

    def test_faces_give_the_components(self):
        rng = random.Random(2)
        seen = set()
        for _ in range(40):
            lengths = [rng.uniform(0.1, 1) for _ in range(3)]
            a, b = rng.uniform(0.1, 0.9), rng.uniform(pi / 2, 3.1)
            near = [fb.least_drop([lengths[i] for i in part], b) - a
                    for part in ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2))]
            if min(map(abs, near)) < 0.01:
                continue
            faces = fb.kept_faces(lengths, a, b)
            points = [f for f in faces if len(f) == 1]
            edges = {f for f in faces if len(f) == 2}
            count = fb.components(points, lambda p: [(v,) for e in edges if p[0] in e for v in e])
            euler = sum((-1) ** (len(f) - 1) for f in faces)
            full = len(faces) == 26
            # On a sphere the blocked part has one component more than the clear part has circles.
            circles = count - euler + full
            blocked = 0 if full else circles + 1
            self.assertEqual(fb.sphere_components(lengths, a, b, 40), (count, blocked))
            seen.add((count, blocked))
        self.assertGreater(len(seen), 3)

    def test_one_link_prices(self):
        for period, s, C, limit, reach in ((8, 1, 1, 20, 3), (8, 2, 1, 20, 2), (10, 1, 2, 22, 2), (6, 2, 3, 24, 3)):
            formula = fb.words_by_formula(period, s, C, limit, reach)
            self.assertEqual(formula, fb.words_by_search(period, s, C, limit, reach))
            prices = sorted(formula.values())
            first = min(period, 4 * C + 6 * s)
            self.assertEqual(prices[:2], [2 * s, 2 * s])
            self.assertEqual(prices[2], first)
            self.assertEqual(prices.count(first), 2 * ((period == first) + (4 * C + 6 * s == first)))

    def test_two_links_three_passes(self):
        for last, corners in ((1.0, 4), (0.5, 2)):
            for factor in (2.2, 2.9, 2.999):
                self.assertEqual(fb.return_collapse(last, 1 / 8, 16, factor), {})
            self.assertEqual(fb.return_collapse(last, 1 / 8, 16, 3.0), {0: corners})

    def test_walk_to_a_corner(self):
        rng = random.Random(3)
        done = 0
        while done < 400:
            n, passes = rng.choice((2, 3, 4)), rng.choice((3, 5))
            lengths = [1.0] + [rng.uniform(0.3, 1) for _ in range(n - 1)]
            a = rng.uniform(0.02, 0.13)
            least = acos(1 - a)
            centre = [rng.choice((0, 1, -1)) * least * rng.random() * 1.3 for _ in range(n)]
            word = []
            for _ in range(passes):
                pose = [c + rng.choice((0, 0, 1)) * rng.uniform(-1.5, 1.5) * least for c in centre]
                word.append(tuple(pose))
            if fb.turning(word) >= 3 * least or any(fb.drop(lengths, u) < a for u in word):
                continue
            done += 1
            corner, prices = fb.walk_to_corner(lengths, a, word)
            self.assertLessEqual(max(prices), prices[0] + 1e-7)
            self.assertLessEqual(len(corner), 2)
            for _, size in corner:
                self.assertAlmostEqual(size, a, places=6)
            self.assertEqual({j for blk, _ in corner for j in range(blk[2], blk[3])}, set(range(passes)))

    def test_example_numbers(self):
        least = acos(1 - 1 / 8)
        self.assertAlmostEqual(least, 0.505361, places=6)
        self.assertLess(3 * least, pi / 2)
        self.assertGreater(2 * 2, pi - least)
        self.assertLess((1 - cos(pi)) / 20, 1 / 8)
        self.assertAlmostEqual(2 * 0.45 + 3 * least, 2.416, places=3)


if __name__ == "__main__":
    unittest.main()
