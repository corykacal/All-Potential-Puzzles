"""Exact voxel replay, including off-program moves and parallel balls."""
from collections import Counter, deque
from dataclasses import replace
from itertools import permutations, product
from random import Random
import unittest

if __package__:
    from .tilt_router import (MACROS, MOVES, PAD, binary_router, carve, decode,
                              edge_layers, router, slide)
else:
    from tilt_router import (MACROS, MOVES, PAD, binary_router, carve, decode,
                             edge_layers, router, slide)


def distances(start, successors, counts=None):
    seen = {start: 0}
    queue = deque([start])
    if counts is not None:
        counts[start] = 1
    while queue:
        at = queue.popleft()
        for nxt in successors(at):
            if nxt not in seen:
                seen[nxt] = seen[at]+1
                queue.append(nxt)
            if counts is not None and seen[nxt] == seen[at]+1:
                counts[nxt] = counts.get(nxt, 0)+counts[at]
    return seen


def swarm(cells, at, move):
    """Resolve foremost balls first, stopping at any earlier settled ball."""
    axis = "XYZ".index(move.upper())
    step = 1 if move.isupper() else -1
    order = sorted(range(len(at)), key=lambda i: -step*at[i][axis])
    filled, target = set(), list(at)
    for i in order:
        pos = list(at[i])
        while True:
            pos[axis] += step
            if tuple(pos) not in cells or tuple(pos) in filled:
                break
            target[i] = tuple(pos)
        filled.add(target[i])
    return tuple(target)


class TiltRouter(unittest.TestCase):
    def test_slab(self):
        random = Random(53)
        for k in (1, 2, 3, 8, 15):
            n = k*k
            for perm in (range(n), [(i % k)*k+i//k for i in range(n)],
                         random.sample(range(n), n)):
                colors = edge_layers(k, perm)
                self.assertEqual(len({(i//k, colors[i]) for i in range(n)}), n)
                self.assertEqual(len({(perm[i] % k, colors[i]) for i in range(n)}), n)
                paths = router(k, perm)
                cells = carve(paths)
                for i, path in enumerate(paths):
                    r, c = divmod(perm[i], k)
                    self.assertEqual(path[-1], (2*(k+r), 2*(k+c), 2*(k+1)))
                    for j, point in enumerate(path):
                        for move in MOVES:
                            target = j
                            if j < 4 and move == "ZYXZ"[j]:
                                target += 1
                            if j and move == "zyxz"[j-1]:
                                target -= 1
                            self.assertEqual(slide(cells, point, move), path[target])

    def test_all_small_pairs(self):
        for n in range(1, 5):
            for pair in product(permutations(range(n)), repeat=2):
                self.assertEqual(binary_router(*pair).audit(), 168*n)

    def test_irregular_sizes(self):
        random = Random(39)
        for n in (5, 10, 31, 63, 101):
            pair = [random.sample(range(n), n) for _ in range(2)]
            board = binary_router(*pair)
            self.assertEqual(board.audit(), 168*n)
            for i, p in enumerate(board.pads):
                for bit, word in enumerate(MACROS):
                    q = p
                    for move in word:
                        q = slide(board.cells, q, move)
                    self.assertEqual(q, board.pads[pair[bit][i]])

    def test_malformed_swarm(self):
        board = binary_router([1, 2, 3, 4, 0], [1, 0, 2, 3, 4])
        random = Random(197)
        words = [MACROS[0], "XzZYyYXZzZyxzYy", MACROS[1]]
        words.extend("".join(random.choices(MOVES, k=70)) for _ in range(12))
        for start in ((0, 1, 2, 3, 4), (0, 2, 3)):
            actual = tuple(board.pads[i] for i in start)
            prefix = ""
            for word in words:
                prefix += word
                bits, phase = decode(prefix)
                indices = start
                for bit in bits:
                    indices = tuple(board.permutations[bit][i] for i in indices)
                for command in word:
                    actual = swarm(board.cells, actual, command)
                self.assertEqual(actual, tuple(board.position(i, phase) for i in indices))

    def test_shortest_programs(self):
        board = binary_router([1, 2, 3, 4, 0], [1, 0, 2, 3, 4])
        ways, physical = {}, {}
        abstract = distances(tuple(range(5)), lambda at: (
            tuple(perm[i] for i in at) for perm in board.permutations), ways)
        real = distances(board.pads, lambda at: (
            swarm(board.cells, at, move) for move in MOVES), physical)
        self.assertEqual(len(abstract), 120)
        self.assertEqual(len(real), 28*len(abstract))
        self.assertEqual(abstract[(0, 1, 4, 2, 3)], 11)
        actual = board.pads
        for bit in "00001010000":
            for move in MACROS[int(bit)]:
                actual = swarm(board.cells, actual, move)
        self.assertEqual(actual, tuple(board.pads[i] for i in (0, 1, 4, 2, 3)))
        for order, cost in abstract.items():
            target = tuple(board.pads[i] for i in order)
            self.assertEqual(real[target], 8*cost)
            self.assertEqual(physical[target], ways[order])
        self.assertEqual(decode("yYy"), ((), PAD))

    def test_connected_even_for_identity(self):
        for n in (1, 2, 4, 7, 13):
            board = binary_router(range(n), range(n))
            seen = distances(board.pads[0], lambda p: (
                q for j in range(3) for step in (-1, 1)
                if (q := p[:j]+(p[j]+step,)+p[j+1:]) in board.cells))
            self.assertEqual(set(seen), board.cells)

    def test_all_command_counts(self):
        board = binary_router([1, 2, 3, 4, 0], [1, 0, 2, 3, 4])
        limit = 48

        def product_prefix(a, b):
            return [sum(a[i]*b[j-i] for i in range(j+1))
                    for j in range(limit+1)]

        # Truncated S and B via multiplication and the recurrence for 1/D.
        inv = [1, 8]
        for _ in range(2, limit+1):
            inv.append(8*inv[-1]-14*inv[-2])
        idle = product_prefix(inv, [1, -5]+[0]*(limit-1))
        letter = [0]*8+inv[:-8]
        factor = product_prefix(inv, [1, -4]+[0]*(limit-1))
        for _ in range(6):
            letter = product_prefix(letter, factor)
        expected = [Counter() for _ in range(limit+1)]
        abstract, weights = Counter({0: 1}), idle
        for _ in range(limit//8+1):
            for j, weight in enumerate(weights):
                for i, ways in abstract.items():
                    expected[j][i] += weight*ways
            nxt = Counter()
            for perm in board.permutations:
                for i, ways in abstract.items():
                    nxt[perm[i]] += ways
            abstract, weights = nxt, product_prefix(weights, letter)
        actual = Counter({board.pads[0]: 1})
        for counts in expected:
            for i, p in enumerate(board.pads):
                self.assertEqual(actual[p], counts[i])
            nxt = Counter()
            for p, ways in actual.items():
                for move in MOVES:
                    nxt[slide(board.cells, p, move)] += ways
            actual = nxt

    def test_rejects_and_damage(self):
        for args in (([], []), ([0], [1]), ([0, 0], [0, 1]), ([0], [True])):
            with self.assertRaises(ValueError):
                binary_router(*args)
        with self.assertRaises(ValueError):
            router(2, range(4), pitch=1)
        board = binary_router([1, 0], [0, 1])
        damaged = replace(board, cells=board.cells-{(0, 9, 0)})
        with self.assertRaises(AssertionError):
            damaged.audit()


if __name__ == "__main__":
    unittest.main()
