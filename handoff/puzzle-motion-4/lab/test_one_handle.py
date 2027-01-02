"""Checks one_handle.py by flooding machines and comparing them with their puzzles."""
from itertools import combinations, product
import random
import unittest

from one_handle import (EXAMPLE, GOAL, START, check, cube, cube_sizes, distances, fork_track,
                        machine, ring_track, shortest_count, solution, track_machine, two_loops,
                        two_states)


def some_move(rng, n, block):
    m = list(range(n))
    rng.shuffle(m)
    return tuple(None if rng.random() < block else c for c in m)


class OneHandle(unittest.TestCase):
    def random_puzzles(self, seed, count, shapes):
        rng = random.Random(seed)
        for _ in range(count):
            block = rng.choice((0, 0.3))
            yield [[some_move(rng, n, block) for _ in range(rng.choice((2,)))]
                   for n in rng.choice(shapes)]

    def test_exact_machine(self):
        for pieces in self.random_puzzles(1, 14, [(3,), (2, 2), (3, 2), (2, 2, 2)]):
            for stay in (True, False):
                check(machine(pieces, stay), pieces)

    def test_y_dials(self):
        for pieces in self.random_puzzles(2, 12, [(2,), (3,), (4,), (2, 2)]):
            m = track_machine(pieces, [fork_track(len(p[0])) for p in pieces])
            self.assertEqual(m.sizes()[1], [4 * len(p[0]) + 1 for p in pieces])
            check(m, pieces)

    def test_every_partial_permutation_on_a_y(self):
        for n in (2, 3):
            every = [m for m in product([None, *range(n)], repeat=n)
                     if len({c for c in m if c is not None}) == sum(c is not None for c in m)]
            for m in every:
                check(track_machine([[m]], [fork_track(n)]), [[m]])

    def test_ring_dials(self):
        for n in (2, 3):
            pieces = [[tuple((c + r) % n for c in range(n)) for r in (1, n - 1)]] * 2
            m = track_machine(pieces, [ring_track(n)] * 2)
            self.assertEqual(m.sizes()[1], [2 * n + 1] * 2)
            check(m, pieces)

    def test_two_loops(self):
        # the number of rounds on loop 1 is the number of moves
        for pieces in self.random_puzzles(3, 6, [(2, 2), (3, 2)]):
            pieces = [p + [p[0][::-1]] for p in pieces]
            pieces = [[m if len({c for c in m if c is not None}) ==
                       sum(c is not None for c in m) else p[0] for m in p] for p in pieces]
            k, two = len(pieces[0]), two_loops(pieces)
            for x in product(*(range(len(p[0])) for p in pieces)):
                plain, _ = distances(pieces, x)
                start = tuple(c * k for c in x)
                both = [[m[1]] for m in two]
                dist, layer = {}, {start}
                # free turns of the pointer, then one counted round on loop 1
                free = [[m[0]] for m in two]
                d = 0
                while layer:
                    closed = set()
                    for y in layer:
                        closed |= set(distances(free, y)[0])
                    closed -= set(dist)
                    for y in closed:
                        dist[y] = d
                    layer = {z for y in closed for z, e in distances(both, y)[0].items() if e == 1}
                    layer -= set(dist)
                    d += 1
                shown = {}
                for y, e in dist.items():
                    self.assertEqual(len({c % k for c in y}), 1)
                    shown.setdefault(tuple(c // k for c in y), set()).add(e)
                self.assertEqual(shown, {y: {e} for y, e in plain.items()})

    def test_two_states(self):
        for pieces in self.random_puzzles(4, 8, [(3, 2), (2, 2, 2), (4,)]):
            small, show = two_states(pieces)
            self.assertTrue(all(len(m) == 2 for d in small for m in d))
            for x in product(*(range(len(p[0])) for p in pieces)):
                plain, _ = distances(pieces, x)
                dist, _ = distances(small, show(x))
                for y in product(*(range(len(p[0])) for p in pieces)):
                    want = plain[y] * (len(pieces) + 1) if y in plain else None
                    self.assertEqual(dist.get(show(y)), want)

    def test_cubes(self):
        sizes = cube_sizes()
        self.assertEqual(sizes["3x3x3"], (13, [(8, 24, 168, 312, 97), (12, 24, 120, 312, 97)]))
        self.assertEqual(sizes["2x2x2, one corner held"], (7, [(7, 21, 93, 147, 85)]))
        six = [(a, e) for a in range(3) for e in (-1, 1)]
        for kind in (2, 3):
            for m in cube(kind, six):
                self.assertEqual(sorted(m), list(range(24)))
                self.assertEqual(sum(c != d for c, d in enumerate(m)), 12 if kind == 3 else 8)

    def test_example(self):
        for size, rounds in ((1, 1), (2, 1), (3, 10)):
            for t in combinations(range(3), size):
                way = solution([EXAMPLE[i] for i in t], tuple(START[i] for i in t),
                               tuple(GOAL[i] for i in t))
                self.assertEqual(len(way), rounds)
        self.assertEqual(shortest_count(EXAMPLE, START, GOAL), 1)
        check(machine(EXAMPLE), EXAMPLE, loops=False)


if __name__ == "__main__":
    unittest.main()
