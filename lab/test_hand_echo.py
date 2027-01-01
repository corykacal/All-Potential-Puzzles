"""Independent box-state searches and full permutation checks for Two Clips."""

from heapq import heappop, heappush
from itertools import combinations_with_replacement, permutations
import unittest

if __package__:
    from . import hand_echo as game
else:
    import hand_echo as game


def search(prices, clips):
    """Dijkstra on jewel placements and an open-lid bit mask, including detours."""
    start = tuple(range(len(prices) + 1))
    best = {(start, 0): (0, 1)}
    queue = [(0, start, 0)]
    wins = {}
    while queue:
        distance, pos, mask = heappop(queue)
        length, count = best[pos, mask]
        if distance != length:
            continue
        if not mask and pos[0] == 0:
            wins[pos[1:]] = length, count
        for i, price in enumerate(prices, 1):
            opened = mask ^ (1 << i)
            if opened.bit_count() > clips:
                continue
            moved = (pos[i],) + pos[1:i] + pos[:1] + pos[i+1:]
            alt = distance + price
            previous = best.get((moved, opened))
            if previous is None or previous[0] > alt:
                best[moved, opened] = alt, count
                heappush(queue, (alt, moved, opened))
            elif previous[0] == alt:
                best[moved, opened] = alt, count + previous[1]
    return wins


def even_pair_programs():
    """Generate balanced two-clip scripts of length 20 on 8 boxes, up to names."""
    def extend(prefix, used, opened):
        if len(prefix) + len(opened) + 2 * (8 - used) > 20:
            return
        if len(prefix) == 20:
            yield prefix
            return
        for i in range(1, min(8, used + 1) + 1):
            if prefix and prefix[-1] == i:
                continue
            next_open = opened ^ {i}
            if len(next_open) <= 2:
                yield from extend(prefix + (i,), max(i, used), next_open)
    return extend((), 0, set())


class TwoClips(unittest.TestCase):
    def check_menu(self, prices, clips):
        n = len(prices)
        oracle = search(prices, clips)
        for goal in permutations(range(1, n + 1)):
            result = game.solve(goal, clips, prices)
            if clips == 2 and set(prices) == {1}:
                self.assertEqual(game.shortest_count(goal), oracle.get(goal, (0, 0))[1])
            if goal not in oracle:
                self.assertIsNone(result)
                continue
            price, word = result
            self.assertEqual(price, oracle[goal][0])
            self.assertEqual(sum(prices[x-1] for x in word), price)
            trace = game.replay(n, word + word[::-1], clips)
            self.assertEqual(trace[len(word)], ((0, *goal), ()))
            self.assertEqual(trace[-1], trace[0])

    def test_every_goal(self):
        for n in range(1, 7):
            for clips in (2, 3):
                self.check_menu((1,) * n, clips)

    def test_weighted(self):
        for prices in combinations_with_replacement((1, 2, 4), 5):
            self.check_menu(prices, 2)
        self.check_menu((1, 2, 4, 8, 8, 2), 2)

    def test_exchange_two_pairs(self):
        goal = (2, 1, 4, 3)
        a = (1, 3, 1, 4, 3, 1, 4, 2, 1, 2)
        b = (1, 3, 2, 1, 4, 3, 2, 4)
        self.assertEqual(game.solve(goal, 2), (10, a))
        self.assertEqual(game.solve(goal, 3), (8, b))
        self.assertEqual(search([1]*4, 2)[goal], (10, 16))
        self.assertEqual(search([1]*4, 3)[goal], (8, 8))
        with self.assertRaises(ValueError):
            game.replay(4, b, 2)
        self.assertNotEqual(game.replay(4, a[:-1], 2)[-1][1], ())
        self.assertIsNone(game.solve(goal, 1))
        self.assertIsNone(game.solve((2, 1, 3, 4), 4))

    def test_borrow_fixed_box(self):
        goal = (2, 1, 4, 3, 5)
        prices = (4, 4, 4, 4, 1)
        cost, program = game.solve(goal, 2, prices)
        self.assertEqual((cost, len(program), program.count(5)), (38, 14, 6))
        self.assertEqual(game.replay(5, program, 2)[-1], ((0, *goal), ()))
        self.assertEqual(search(prices, 2)[goal][0], 38)
        self.assertEqual(search(prices[:-1], 2)[goal[:-1]][0], 40)

    def test_four_pairs_up_to_renaming(self):
        count = 0
        for word in even_pair_programs():
            p = list(range(9))
            for x in word:
                p[0], p[x] = p[x], p[0]
            if p[0] == 0 and all(i != p[i] and p[p[i]] == i for i in range(1, 9)):
                count += 1
        # Assign the four cycles to target pairs in any order, either way around.
        self.assertEqual(count, 4)
        self.assertEqual(game.shortest_count((2, 1, 4, 3, 6, 5, 8, 7)), count * 24 * 2**4)

    def test_permutation_table(self):
        rows = list(permutations((1, 2, 3)))
        for clips in (2, 3):
            programs = game.table(rows, clips)
            for u, first in zip(rows, programs):
                for v, second in zip(rows, programs):
                    trace = game.replay(6, first + second, clips)
                    self.assertEqual(trace[len(first)][1], ())
                    pos, opened = trace[-1]
                    self.assertEqual((pos[0], opened), (0, ()))
                    for j, place in enumerate(u, 1):
                        self.assertEqual(pos[v[place-1]], j)
                        self.assertEqual(pos[3 + v[place-1]], 3 + j)

    def test_minimum_extra_outputs(self):
        rows = list(permutations((1, 2, 3)))
        for clips in (2, 3):
            programs = game.table(rows, clips, compact=True)
            oracle = search([1] * 5, clips)
            for row, program in zip(rows, programs):
                pos, opened = game.replay(5, program, clips)[-1]
                self.assertEqual((pos[0], opened), (0, ()))
                self.assertEqual(tuple(pos.index(i) for i in range(1, 4)), row)
                odd = sum(a > b for j, a in enumerate(row) for b in row[j+1:]) % 2
                self.assertEqual(pos[4:], (5, 4) if odd else (4, 5))
                self.assertEqual(oracle[pos[1:]][0], len(program))
        self.assertEqual(len(game.table([(2, 3, 1)], compact=True)[0]), 6)

    def test_long_cycles(self):
        for a in range(2, 24, 2):
            for b in range(2, 24, 2):
                goal = (*range(2, a+1), 1, *range(a+2, a+b+1), a+1)
                for clips in (2, 3):
                    length, word = game.solve(goal, clips)
                    self.assertEqual(length, 2 * (a + b) + (2 if clips == 2 else 0))
                    self.assertEqual(game.replay(a+b, word, clips)[-1], ((0, *goal), ()))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            game.solve((1, 1))
        with self.assertRaises(ValueError):
            game.solve((1, 2), prices=(0, 1))
        with self.assertRaises(ValueError):
            game.table([(1,), (2, 1)])
