"""Exhaustive card damage, simple-layer counts and direct physical tilt checks."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import unittest

if __package__:
    from .repair_puzzle import all_labelings, bounds, build, example, odd_bound, repair, replay
    from .tilt_board import CODES, binary, direct, port, tilt, tray
else:
    from repair_puzzle import all_labelings, bounds, build, example, odd_bound, repair, replay
    from tilt_board import CODES, binary, direct, port, tilt, tray


def solutions(puzzle):
    for bits in product("01", repeat=puzzle.length):
        word = "".join(bits)
        path = replay(puzzle, bits)
        if path[-1] == puzzle.layers[-1][0]:
            yield word, path[:-1]


def distance(x, y):
    return sum(a != b for a, b in zip(x, y))


class TestRepair(unittest.TestCase):
    def test_graph_capacity(self):
        # Every next vertex takes a nonempty subset of the previous path counts.
        vectors = [{(1,)}]
        for h in range(1, 9):
            new = set()
            for i, old in enumerate(vectors):
                for counts in old:
                    sums = {0}
                    for a in counts:
                        sums |= {s+a for s in sums}
                    new.update(combinations_with_replacement(sorted(sums-{0}), h-i+1))
            vectors.append(new)
            self.assertEqual(max(map(sum, new)), 2**h)
            best = max([1]+[sum(v) for v in new if sum(v) % 2])
            self.assertEqual(best, odd_bound(h))

    def test_code_and_maze(self):
        for h, q, odd in product(range(5), range(1, 4), (False, True)):
            game = build(h, q, odd=odd)
            wins = list(solutions(game))
            self.assertEqual(len(wins), game.count)
            self.assertEqual(game.count, bounds(len(game.table[0]), game.length, q)[int(odd)])
            for (x, px), (y, py) in combinations(wins, 2):
                self.assertGreaterEqual(distance(x, y), q+1)
                self.assertGreaterEqual(distance(px, py), q)
            cells = tray(*game.table)
            goal = port(game.layers[-1][0])
            self.assertEqual(direct([cells], [port(0)])[(goal,)][:2], (4*game.length, game.count))

    def test_padded_and_erased(self):
        for q in range(1, 5):
            p = build(5, q, length=5*q+4)
            encoded = repair(p, "?"*p.length, [None]*(p.length-1))
            self.assertEqual(encoded["nearest"], 15)
            self.assertEqual(binary([p.table], [0])[(len(p.table[0])-1,)][:2], (p.length, 15))

    def test_all_two_changes(self):
        game, _ = example()
        for bits, pads in solutions(game):
            card = list(bits)+list(pads)
            for i, j in combinations(range(len(card)), 2):
                for a, b in product("01" if i < 7 else range(14), "01" if j < 7 else range(14)):
                    broken = card.copy()
                    broken[i], broken[j] = a, b
                    result = repair(game, "".join(broken[:7]), broken[7:])
                    self.assertEqual((result["nearest"], result["turns"]), (1, bits))
        result = repair(game, "0110111", (1, 4, 5, 7, 10, 12))
        self.assertEqual((result["turns"], result["changes"]), ("1110111", 2))

    def test_all_labelings(self):
        hist, optimum = all_labelings()
        self.assertEqual(hist, {7: 55374, 6: 9978, 5: 176, 4: 8})
        self.assertEqual(optimum, (4, 80))

    def test_actual_slips(self):
        game, stats = example()
        self.assertEqual(stats["worst_cases"], {7: 835, 6: 175, 5: 12, 4: 2})
        self.assertEqual(stats["total"], 80)
        cells = tray(*game.table)
        self.assertEqual(len(cells), 1826)
        goal = port(13)
        self.assertEqual(direct([cells], [port(0)])[(goal,)][:2], (28, 5))
        expenses = Counter()
        for bits, pads in solutions(game):
            for change in range(7):
                pos = port(0)
                for i, b in enumerate(bits):
                    for command in CODES[int(b) ^ (i == change)]:
                        pos = tilt(cells, pos, command)
                expenses[direct([cells], [pos])[(goal,)][0]] += 1
        self.assertEqual(expenses, {4: 8, 8: 16, 12: 4, 16: 7})


if __name__ == "__main__":
    unittest.main()
