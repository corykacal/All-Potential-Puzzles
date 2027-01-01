"""Direct queue oracle for the Half Turn layout and return prices."""

from collections import deque
from itertools import combinations, permutations, product
import unittest

if __package__:
    from . import hand_shuttle as game
else:
    import hand_shuttle as game


def orbit(bits):
    tiles = deque(bits)
    states = []
    while True:
        states.append(tuple(tiles))
        tiles.append(1 - tiles.popleft())
        if tuple(tiles) == states[0]:
            return states


def changes(bits):
    return sum(x != y for x, y in zip(bits, bits[1:] + (1-bits[0],)))


def oracle(states):
    """Enumerate every slit, pair and triple, timing each observed pattern."""
    n = len(states[0])
    result = []
    for r in range(1, 4):
        worst = 0
        for cols in combinations(range(n), r):
            seen = {}
            for t, bits in enumerate(states):
                key = tuple(bits[i] for i in cols)
                seen.setdefault(key, []).append(t)
            if r == 2 and len(seen) != 4:
                return None
            for times in seen.values():
                for start, end in zip(times, times[1:] + [len(states)+times[0]]):
                    worst = max(worst, end-start-1)
        result.append(worst)
    return tuple(result)


def lengths(bits):
    points = [i for i, (a, b) in enumerate(zip(bits, bits[1:] + (1-bits[0],)))
              if a != b]
    return tuple(sorted(y-x for x, y in zip(points, points[1:]+[len(bits)+points[0]])))


class HalfTurn(unittest.TestCase):
    def test_every_three_change_row(self):
        for n in range(3, 14):
            visited = set()
            scores = {}
            for bits in product((0, 1), repeat=n):
                if bits in visited or changes(bits) != 3:
                    continue
                states = orbit(bits)
                visited.update(states)
                run = lengths(bits)
                observed = oracle(states)
                self.assertEqual(observed, game.prices(run), run)
                for s in states:
                    self.assertEqual(changes(s), 3)
                if observed:
                    self.assertEqual(len(states), 2*n)
                    scores[run] = observed[1]
            if n >= 8:
                self.assertEqual(min(scores.values()), (4*n+2)//3)
                best = {r for r, v in scores.items() if v == min(scores.values())}
                self.assertEqual(set(game.designs(n)), best)
                for cap in range((n+5)//3, 2*n//3+1):
                    trade = min(price for r, price in scores.items() if r[2] <= cap)
                    self.assertEqual(trade, 2*n-cap)
                q, residue = divmod(n, 3)
                if residue == 2:
                    tight = min(v for r, v in scores.items() if r[2] <= q+1)
                    relaxed = min(v for r, v in scores.items() if r[2] <= q+2)
                    self.assertEqual((tight, tight-relaxed), (2*n-1, q+1))

    def test_independent_pair_return(self):
        for run in ((1, 3, 8), (2, 2, 11), (1, 6, 6), (2, 5, 6), (3, 4, 17)):
            bits = tuple(map(int, game.row(run)))
            states = orbit(bits)
            n = sum(run)
            worst = 0
            for phase, old in enumerate(states):
                for i, j in combinations(range(n), 2):
                    feeds = 0
                    tiles = deque(states[(phase+1) % len(states)])
                    while tiles[i] != old[i] or tiles[j] != old[j]:
                        tiles.append(1 - tiles.popleft())
                        feeds += 1
                    worst = max(worst, feeds)
            self.assertEqual(worst, game.prices(run)[1])

    def test_three_windows_force_full_cost(self):
        for run in ((1, 3, 8), (2, 2, 11), (1, 6, 6), (2, 5, 6)):
            for order in permutations(run):
                a, b, _ = run
                third = a+2
                # At a transition, a further look distinguishes the unique run.
                snapshot = "100" if a == b else "101"
                witnesses = []
                for phase in range(2*sum(run)):
                    pic, _, restored, moves = game.photo(order, phase, (1, 2, third))
                    if pic[0:2] + pic[third-1] == snapshot:
                        self.assertEqual(pic, restored)
                        witnesses.append(moves)
                self.assertEqual(witnesses, [2*sum(run)-1])

    def test_published_example(self):
        self.assertEqual(list(game.designs(12)), [(1, 3, 8)])
        self.assertEqual(game.photo((1, 3, 8), 11, (1, 4)),
                         ("010001111111", "100011111111", "000000001000", 16))
        self.assertEqual(game.photo((1, 3, 8), 23, (1, 2, 3))[-1], 23)
        self.assertEqual(game.prices((4, 4, 4)), None)
        self.assertEqual(game.prices((1, 2, 9)), (9, 18, 23))
        self.assertEqual(len(orbit((0,)*4 + (1,)*4 + (0,)*4)), 8)

    def test_classification(self):
        for n in range(8, 101):
            expected = set()
            for a in range(1, n//3+1):
                for b in range(a, (n-a)//2+1):
                    run = (a, b, n-a-b)
                    cost = game.prices(run)
                    if cost and cost[1] == (4*n+2)//3:
                        expected.add(run)
            self.assertEqual(set(game.designs(n)), expected)

    def test_generate_worst_inspection(self):
        for n in range(4, 22):
            for a in range(1, n-1):
                for b in range(1, n-a):
                    run = (a, b, n-a-b)
                    if len(set(run)) == 1:
                        with self.assertRaises(ValueError):
                            game.trap(run, 2)
                        continue
                    for count, price in enumerate(game.prices(run), 1):
                        phase, windows = game.trap(run, count)
                        self.assertEqual(len(windows), count)
                        self.assertEqual(game.photo(run, phase, windows)[-1], price)

    def test_input_errors(self):
        with self.assertRaises(ValueError):
            list(game.designs(7))
        for run in ((0, 1, 1), (-1, 3, 8), (2, 3)):
            with self.assertRaises(ValueError):
                game.row(run)
        for windows in ((), (1, 1), (0,), (13,)):
            with self.assertRaises(ValueError):
                game.photo((1, 3, 8), 0, windows)


if __name__ == "__main__":
    unittest.main()
