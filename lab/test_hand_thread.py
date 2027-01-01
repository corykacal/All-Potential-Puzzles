"""Check Hub and Rim with subset tests and an independent small search."""
from itertools import combinations, permutations, product
import unittest

if __package__:
    from . import hand_thread as game
else:
    import hand_thread as game


def diagrams(left, live=(), next_id=1):
    """All words with exactly two of each letter, modulo renaming and sign."""
    if not left and not live:
        yield ()
    if left:
        for w in diagrams(left - 1, live + (next_id,), next_id + 1):
            yield (next_id,) + w
    for i, x in enumerate(live):
        for w in diagrams(left, live[:i] + live[i + 1:], next_id):
            yield (-x,) + w


def caught(word, keep):
    """Reduce by repeated local erasure rather than a streaming stack."""
    w = [x for x in word if abs(x) in keep]
    while True:
        for j in range(len(w) - 1):
            if w[j] + w[j + 1] == 0:
                del w[j:j + 2]
                break
        else:
            return bool(w)


class HubAndRim(unittest.TestCase):
    def test_no_twelve(self):
        count = 0
        for w in diagrams(6):
            count += 1
            degree = [0] * 6
            for a, b in combinations(range(1, 7), 2):
                if caught(w, (a, b)):
                    degree[a - 1] += 1
                    degree[b - 1] += 1
            self.assertNotEqual(sorted(degree), [3, 3, 3, 3, 3, 5])
        self.assertEqual(count, 10395)

    def test_challenges(self):
        for sizes, price, expected in [
            ((5,), 14, "badcaeAhDEBCAH"),
            ((5, 5), 24, "hCehDaEbFiGjHIkHJfKgAcBd"),
        ]:
            cost, word = game.solve(sizes)
            self.assertEqual((cost, game.display(word)), (price, expected))
            self.assertIsNone(game.audit(sizes, word))
            self.assertIsNotNone(game.audit(sizes, word[:-1]))
        self.assertEqual(game.project(game.solve((5,))[1], {2, 4}), ())
        self.assertTrue(game.project(game.solve((5,))[1], {2, 3}))

    def test_weighted(self):
        for sizes in [(n,) for n in range(5, 13)] + [(5, 5), (5, 7), (6, 6), (5, 9)]:
            for center in (0, 1, 8):
                prices = [center] + [2 + i % 3 for i in range(1, sum(sizes) + 1)]
                cost, word = game.solve(sizes, prices)
                self.assertEqual(cost, sum(prices[abs(x) - 1] for x in word))
                self.assertIsNone(game.audit(sizes, word))
        for center in (0, 1, 8):
            _, word = game.solve((5, 5, 5), [center] + [1] * 15)
            self.assertIsNone(game.audit((5, 5, 5), word))

    def test_prices_vs_all_choices(self):
        sizes = (5, 6, 7, 8, 9, 12, 14, 17)
        for center in (0, 1, 2, 5, 20):
            for shift in range(6):
                minima = [(i + shift) % 6 for i in range(len(sizes))]
                prices = [center] + [p for p, n in zip(minima, sizes) for _ in range(n)]
                candidates = []
                for thin in product((0, 1), repeat=len(sizes)):
                    extra = sum((n - 3) // 2 for t, n in zip(thin, sizes) if t)
                    repeated = sum(p for t, p in zip(thin, minima) if not t)
                    candidates.append(2 * (repeated + center * ((extra + 1) // 2)))
                cost, word = game.solve(sizes, prices)
                self.assertEqual(cost, 2 * sum(prices) + min(candidates))
                self.assertEqual(cost, sum(prices[abs(x) - 1] for x in word))
                pairs = game.edges(sizes)
                for a, b in combinations(range(1, len(prices) + 1), 2):
                    self.assertEqual(caught(word, {a, b}), (a, b) in pairs)

    def test_three_way_trap(self):
        _, good = game.solve((5, 5))
        bad = good + (2, 4, -2, -4, 7, 4, 2, -4, -2, -7)
        for keep in combinations(range(1, 12), 2):
            self.assertEqual(game.project(bad, keep), game.project(good, keep))
        self.assertTrue(caught(bad, (2, 4, 7)))
        self.assertFalse(caught(good, (2, 4, 7)))

    def test_parallel_readers(self):
        for n, mode, count, turns in [(5, "cords", 3, 24), (6, "cords", 3, 30),
                                       (6, "turns", 4, 28)]:
            commands = game.readers((n,), mode)
            self.assertEqual(len(commands), count)
            pegs = range(1, n + 2)
            self.assertEqual(sum(len(game.scan(c, pegs)) for c in commands), turns)
            pairs = game.edges((n,))
            for length in range(n + 2):
                for seq in permutations(pegs, length):
                    verdict = any(caught(game.scan(c, seq), {1, 2, 3}) for c in commands)
                    self.assertEqual(verdict, any(a in seq and b in seq for a, b in pairs))
            self.assertFalse(any(caught(game.scan(c, (2, 3, 2)), {1, 2, 3}) for c in commands))

    def test_equal_leaf_shortcut(self):
        cmds = game.readers((6,))
        cmds[0][3] = (3,)
        self.assertFalse(any(caught(game.scan(c, (7, 2, 3)), {1, 2, 3}) for c in cmds))
        cmds[0][3] = (-3,)
        self.assertFalse(any(caught(game.scan(c, (7, 3, 2)), {1, 2, 3}) for c in cmds))

    def test_every_budget(self):
        sizes = (5, 6, 9, 12)
        pegs = range(1, sum(sizes) + 2)
        pairs = game.edges(sizes)
        with self.assertRaises(ValueError):
            game.readers(sizes, budget=16)
        for budget in range(17, 25):
            commands = game.readers(sizes, budget=budget)
            self.assertLessEqual(len(commands), budget)
            # 32 rim pegs, at least 2 + 2 + 3 + 4 hub-bearing stars.
            self.assertEqual(sum(len(game.scan(c, pegs)) for c in commands),
                             128 + 2 * max(11, 32 - budget))
            for pair in combinations(pegs, 2):
                self.assertEqual(any(caught(game.scan(c, pair), {1, 2, 3})
                                     for c in commands), pair in pairs)

    def test_bad_input(self):
        for sizes, prices in [((), None), ((4,), None), ((5,), [-1] * 6), ((5,), [1] * 5)]:
            with self.assertRaises(ValueError):
                game.solve(sizes, prices)


if __name__ == "__main__":
    unittest.main()
