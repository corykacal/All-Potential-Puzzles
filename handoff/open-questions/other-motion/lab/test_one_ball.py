import itertools
import random
import unittest

from lab.one_ball import longest_wait, tray


class OneBall(unittest.TestCase):
    def test_all_small(self):
        for n in (1, 2, 3):
            pairs = [(p, q) for p in range(n) for q in range(n) if p != q]
            for r in range(len(pairs) + 1):
                for moves in itertools.combinations(pairs, r):
                    self.assertLessEqual(longest_wait(n, set(moves)), 4 * n + 6)

    def test_random(self):
        rng = random.Random(1)
        for n in (4, 5, 6):
            pairs = [(p, q) for p in range(n) for q in range(n) if p != q]
            for _ in range(15):
                moves = {m for m in pairs if rng.random() < rng.choice((.2, .5, .9))}
                self.assertLessEqual(longest_wait(n, moves), 4 * n + 6)

    def test_size(self):
        for n in range(1, 7):
            cells = tray(n, set())
            xs, ys = {x for x, _ in cells}, {y for _, y in cells}
            self.assertEqual((max(xs) - min(xs) + 1, max(ys) - min(ys) + 1), (10 * n - 1, 8 * n - 1))


if __name__ == "__main__":
    unittest.main()
