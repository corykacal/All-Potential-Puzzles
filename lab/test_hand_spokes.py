"""Compare Eight Cups with direct sharing, without using the failure graph."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random
import unittest

if __package__:
    from . import hand_spokes as game
else:
    import hand_spokes as game


def play(n, moves, missed=(), start=0):
    """Dyadic arithmetic for an arbitrary list of operations and initial cup."""
    amounts = [0] * n
    amounts[start] = 1 << len(moves)
    for i, (a, b) in enumerate(moves, 1):
        if i not in missed:
            amounts[a] = amounts[b] = (amounts[a] + amounts[b]) // 2
    return amounts


def works(n, moves, missed=()):
    return all(len(set(play(n, moves, missed, i))) == 1 for i in range(n))


def pairs(d, order):
    return [e for v in order for e in game.matching(d, v)]


class EightCups(unittest.TestCase):
    def test_examples(self):
        ok = (1, 2, 5, 3, 4, 6)
        bad = (1, 2, 3, 4, 5, 6)
        self.assertEqual(game.trace(3, ok, (3,))[-1], (4,) * 8)
        self.assertEqual(game.trace(3, bad, (4,))[-1], (5, 3, 3, 5, 3, 5, 5, 3))
        self.assertEqual(game.weakest(3, ok), (1, 4))
        self.assertEqual(game.weakest(3, bad), (4,))
        self.assertFalse(works(8, pairs(3, bad), (13,)))
        self.assertEqual(game.repairs(), (2, [ok, (1, 3, 4, 2, 5, 6)]))
        for four in combinations(range(1, 7), 4):
            self.assertTrue(works(8, pairs(3, four)))

    def test_all_six_round_orders_every_missed_pair(self):
        counts = Counter()
        for order in permutations(range(1, 7)):
            moves = pairs(3, order)
            failures = [i for i in range(1, 25) if not works(8, moves, (i,))]
            rounds = tuple(sorted({(i - 1) // 4 + 1 for i in failures}))
            red = []
            for t in range(1, 7):
                replay = game.trace(3, order, (t,))
                self.assertTrue(all(x.denominator == 1 for row in replay for x in row))
                if replay[-1][0] != 4:
                    red.append(t)
            self.assertEqual(rounds, tuple(red))
            self.assertEqual(len(failures), 4 * len(rounds))
            self.assertEqual(len(game.weakest(3, order)), 1 if red else 2)
            counts[rounds or "safe"] += 1
        self.assertEqual(dict(counts), {(3,): 144, (4,): 144, "safe": 432})
        self.assertEqual(game.census(), dict(counts))

    def test_red_start_maximizes_error(self):
        # Zero or one failure in each round. Enumerate both possible pairs.
        for order in product(range(1, 4), repeat=4):
            moves = pairs(2, order)
            for choices in product((0, 1, 2), repeat=4):
                failed = [2 * t + p for t, p in enumerate(choices) if p]
                red = [2 * t + 1 for t, p in enumerate(choices) if p]
                target = 1 << (len(moves) - 2)
                worst = play(4, moves, red)[0] - target
                for i in range(4):
                    error = max(abs(x - target) for x in play(4, moves, failed, i))
                    self.assertLessEqual(error, worst)

    def test_pair_layers_and_xor_agree(self):
        for length in range(6):
            for order in product(range(1, 4), repeat=length):
                self.check_small(4, pairs(2, order), game.weakest(2, order))
        # These operations are unconstrained and need not belong to rounds.
        rng = Random(17)
        choices = list(combinations(range(4), 2))
        for _ in range(60):
            lead = rng.choices(choices, k=4)
            trail = rng.choices(choices, k=3)
            self.check_small(4, lead + pairs(2, (1, 2)) + trail)

    def check_small(self, n, moves, expected=None):
        witness, wins = game.pair_certificate(n, moves)
        shortest = next(s for size in range(len(moves) + 1)
                        for s in combinations(range(1, len(moves) + 1), size)
                        if not works(n, moves, s))
        self.assertEqual(witness, shortest)
        self.assertEqual(len(wins), len(shortest))
        if expected is not None:
            self.assertEqual(len(expected), len(shortest))
            missed = tuple(1 + (t - 1) * (n // 2) for t in expected)
            self.assertNotEqual(len(set(play(n, moves, missed))), 1)
        indices = [i for layer in wins for i in layer]
        self.assertEqual(len(indices), len(set(indices)))
        for layer in wins:
            self.assertTrue(works(n, [moves[i - 1] for i in layer]))

    def test_interleaved_layers(self):
        order = (1, 2, 4, 7, 8, 11, 13, 14)
        self.assertFalse(works(16, pairs(4, order[:4])))
        self.assertFalse(works(16, pairs(4, order[4:])))
        self.assertEqual(len(game.weakest(4, order)), 2)
        self.assertTrue(all(works(16, pairs(4, order), (i,)) for i in range(1, 65)))

    def test_distinct_pair_capacity(self):
        for d in range(1, 8):
            blocks = (2**d - 1) // d
            order = game.distinct_rounds(d, blocks - 1)
            self.assertEqual(len(set(order)), blocks * d)
            self.assertEqual(len(game.weakest(d, order)), blocks)
            with self.assertRaises(ValueError):
                game.distinct_rounds(d, blocks)
        self.assertEqual(len(game.weakest(3, (1, 2, 4) * 4)), 4)


if __name__ == "__main__":
    unittest.main()
