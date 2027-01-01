"""Notched Quilt. Test scripts against real notch coordinates."""
from collections import Counter
from itertools import combinations, permutations, product
import unittest

if __package__:
    from . import hand_probe as game
else:
    import hand_probe as game


def graphs(n):
    pairs = tuple(combinations(range(n), 2))
    for bits in product((0, 1), repeat=len(pairs)):
        yield tuple(e for e, present in zip(pairs, bits) if present)


def orbit(word):
    return {w[i:]+w[:i] for i in range(len(word)) for w in (word, word[::-1])}


class NotchedQuilt(unittest.TestCase):
    def test_single_corner_cycle(self):
        for i, (x, y) in enumerate(game.POSES):
            result = i
            for op in (game.ROW, game.COLUMN)*2:
                result = op[result]
            self.assertEqual(game.POSES[result], (-x, -y))
        self.assertEqual(len(set(game.POSES)), 8)

    def test_nine_tiles(self):
        target = game.diagonal(3)
        menu = game.line(3)
        solution = game.solve(3, menu)
        self.assertEqual(game.display(solution.moves), "R12 C23 R3 C3 R23 C12 R1 C1")
        variants = orbit(solution.moves)
        self.assertEqual(len(variants), 16)
        self.assertTrue(all(game.replay(target, menu, w) for w in variants))
        self.assertEqual(sum(w[:2] == (3, -6) for w in variants), 1)
        w = list(solution.moves)
        w[1], w[2] = w[2], w[1]
        self.assertFalse(game.replay(target, menu, w))
        swapped = (2, 1, 4)
        self.assertTrue(game.replay(swapped, menu, (3, -6, 4, -4, 1, 4, -3, 2, -1)))

    def test_direct_physical_search(self):
        for edges in graphs(3):
            scores = game.census(3, edges)
            self.assertEqual(len(scores), 512)
            solution = game.solve(3, edges)
            length, count = scores[game.goal(game.diagonal(3))]
            self.assertEqual(length, len(solution.moves))
            if solution.count is not None:
                self.assertEqual(count, solution.count)
            if edges == game.line(3):
                for p in permutations(range(3)):
                    row = tuple(1 << i for i in p)
                    expected = (8, 16) if p[1] == 1 else (9, 288)
                    self.assertEqual(scores[game.goal(row)], expected)
            if not edges:
                self.assertEqual((length, count), (12, 8376))

    def test_all_free_targets(self):
        scores = game.census(3, None)
        for rows in product(range(8), repeat=3):
            word, count = game.free_solution(rows)
            self.assertTrue(game.replay(rows, None, word))
            self.assertEqual(scores[game.goal(rows)], (len(word), count))

    def test_ordering_solver_against_permutations(self):
        for n in range(1, 6):
            for edges in graphs(n):
                words = Counter(sum(tuple(sorted((p[i-1], p[i]))) not in edges
                                    for i in range(1, n))
                                for p in permutations(range(n)))
                shortest, count = game.solve(n, edges)
                self.assertEqual(len(shortest), 2*n+2*(1+min(words)))
                self.assertTrue(game.replay(game.diagonal(n), edges, shortest))
                occurrences = Counter((m > 0, i) for m in shortest for i in game.labels(abs(m)))
                self.assertEqual(occurrences, {(s, i): 2 for s in (True, False) for i in range(n)})
                if words[0] and n > 1:
                    self.assertEqual(count, 2*(n+1)*words[0])

    def test_permutation_and_count(self):
        edges = tuple(combinations(range(4), 2))
        solutions = set()
        for order in permutations(range(4)):
            if order[0] < order[-1]:
                solutions.update(orbit(game.sew(order)))
        self.assertEqual(len(solutions), 240)
        for w in solutions:
            self.assertTrue(game.replay(game.diagonal(4), edges, w))
        self.assertEqual(game.solve(4, edges).count, len(solutions))

    def test_input_limits(self):
        for bad in (((0, 0),), ((1, 3),), ((-1, 2),)):
            with self.assertRaises(ValueError):
                game.solve(3, bad)
        with self.assertRaises(ValueError):
            game.replay(game.diagonal(3), game.line(3), (5,))
        with self.assertRaises(ValueError):
            game.free_solution((4, 2))


if __name__ == "__main__":
    unittest.main()
