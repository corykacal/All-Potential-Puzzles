"""Switchyard. In-memory checks of research/boards/dock_partitions.md, Python 3.10+.

Columns are bit masks, starting with the top row in the least significant bit.
Use --full to include all tables whose smaller side has at most five labels.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
import sys
import unittest

if __package__:
    from . import dock_rank
else:
    import dock_rank


GAME = (1, 2, 4, 14, 13, 11)
BLOCK = ("001001", "010010", "011110", "100010", "101101", "110101")
PINNED = [(9, 54), (22, 20), (22, 34), (31, 1), (31, 8)]


def residual(vector, basis):
    for pivot, row in basis:
        if vector[pivot]:
            vector = tuple((x - vector[pivot]*y) % 251 for x, y in zip(vector, row))
    return vector


def span(columns):
    """For the small census all nonzero minors have absolute value < 251."""
    basis = []
    for vector in columns:
        z = residual(vector, basis)
        if any(z):
            i = next(i for i, x in enumerate(z) if x)
            scale = pow(z[i], -1, 251)
            basis.append((i, tuple(x*scale % 251 for x in z)))
    return basis


def distinct(n, columns):
    return len({tuple(c >> i & 1 for c in columns) for i in range(n)}) == n


@cache
def parts(mask):
    """Every set partition once by choosing the block of the least row."""
    if not mask:
        return ((),)
    j, out = mask, []
    while j:
        if j & (mask & -mask):
            out.extend((j,)+r for r in parts(mask ^ j))
        j = (j-1) & mask
    return tuple(out)


@cache
def patterns(n, col, cap):
    """A uniform block on mask M always has key (M,0), for either color.
    A mixed block needs the exact same coloring whenever the dock recurs.
    """
    return tuple(frozenset((m, (m & col) % m) for m in blocks)
                 for blocks in parts((1 << n)-1) if len(blocks) <= cap)


def feasible(n, columns, cap):
    choices = [patterns(n, c, cap) for c in columns]

    @cache
    def search(used):
        branch = None
        for options in choices:
            if any(p <= used for p in options):
                continue
            if len(used) >= cap:
                return False
            extend = [used | p for p in options if len(used | p) <= cap]
            if not extend:
                return False
            if branch is None or len(extend) < len(branch):
                branch = extend
        return branch is None or any(search(s) for s in sorted(branch, key=len))

    result = search(frozenset())
    search.cache_clear()
    return result


def layouts():
    """Retain actual column choices to count all minimum partitions."""
    selected = []

    def visit(used):
        if len(selected) == len(GAME):
            yield sorted((m, sum(1 << j for j, p in enumerate(selected) if (m,t) in p))
                         for m, t in used)
            return
        for blocks in patterns(5, GAME[len(selected)], 5):
            if len(used | blocks) <= 5:
                selected.append(blocks)
                yield from visit(used | blocks)
                selected.pop()

    yield from visit(frozenset())


def marks(n, columns, limit):
    """Choose different rows and forbid every pair with equal differences."""
    chosen = []

    def visit(i):
        if len(chosen) == limit:
            return True
        if len(chosen) + n-i < limit:
            return False
        for c in columns:
            if all((c >> i & 1) - (c >> j & 1) != (d >> i & 1) - (d >> j & 1)
                   for j, d in chosen):
                chosen.append((i, c))
                if visit(i+1):
                    return True
                chosen.pop()
        return visit(i+1)

    return visit(0)


def deficient(n):
    """Every rank-deficient subset extends into a hyperplane on cube points."""
    vec = [tuple(1 + (x >> i & 1) for i in range(n)) for x in range(1 << n)]
    planes = set()
    for generators in combinations(vec, n-1):
        basis = span(generators)
        if len(basis) < n-1:
            continue
        plane = tuple(x for x, v in enumerate(vec) if not any(residual(v, basis)))
        if len(plane) >= n and distinct(n, plane):
            planes.add(plane)
    candidates = {cols for p in planes for size in range(n, len(p)+1)
                  for cols in combinations(p, size) if distinct(n, cols)}
    return vec, candidates


def images(n, cols):
    for perm in permutations(range(n)):
        yield tuple(sorted(sum(((x >> i) & 1) << j for j, i in enumerate(perm))
                           for x in cols))


def census(n):
    vec, remaining = deficient(n)
    count = len(remaining)
    classes, bad = 0, set()
    for cols in sorted(remaining):
        if cols not in remaining:
            continue
        classes += 1
        remaining.difference_update(images(n, cols))
        if marks(n, cols, n):
            continue
        rank = len(span(vec[x] for x in cols))
        clique = next(k for k in range(n-1, 0, -1) if marks(n, cols, k))
        if not feasible(n, cols, max(rank, clique)):
            bad.add(cols)
    return count, classes, bad


def paired_board():
    """Both end banks have eight switches. A dock has one. Flip edges are reversible."""
    size, gates = dock_rank.links("pinched")
    graph = defaultdict(set)
    dock, pulse = 1 << (size+1), 1 << size

    def chamber(d, bank, bit):
        masks = {dock, dock | pulse} | set(range(1, pulse)) | {pulse | f for f in gates[bit]}
        poses = {m: (d, bank, m) for m in masks}
        poses[dock], poses[pulse-1] = d, bank
        for m, u in poses.items():
            for i in range(size+2):
                if (m ^ (1 << i)) in poses:
                    graph[u].add(poses[m ^ (1 << i)])

    for d, (rows, cols) in enumerate(PINNED):
        left = [i for i in range(5) if rows >> i & 1]
        right = [j for j in range(6) if cols >> j & 1]
        vary_by_row = len({GAME[j] & rows for j in right}) == 1
        for i in left:
            chamber(d, ("s", i), (GAME[right[0]] >> i & 1) if vary_by_row else 0)
        for j in right:
            chamber(d, ("t", j), 0 if vary_by_row else (GAME[j] >> left[0] & 1))
    return graph


class DockTests(unittest.TestCase):
    def test_game(self):
        self.assertEqual([len(parts((1 << n)-1)) for n in range(1, 6)], [1, 2, 5, 15, 52])
        self.assertTrue(marks(5, GAME, 4))
        self.assertFalse(marks(5, GAME, 5))
        self.assertFalse(feasible(5, GAME, 4))
        costs, pinned = Counter(), []
        for layout in layouts():
            self.assertEqual(len(layout), 5)
            cost = sum(m.bit_count() + c.bit_count() for m, c in layout)
            costs[cost] += 1
            if cost == 28 and any(m & 1 and m.bit_count() == 2 for m, c in layout):
                pinned.append(layout)
            for i in range(5):
                for j in range(6):
                    self.assertEqual(sum((m >> i & 1)*(c >> j & 1) for m, c in layout), 1)
            for m, c in layout:
                slices = {s & m for j, s in enumerate(GAME) if c >> j & 1}
                self.assertTrue(len(slices) == 1 or slices <= {0, m})
        self.assertEqual(costs, {28: 3, 31: 4, 35: 1})
        self.assertEqual(pinned, [PINNED])

    def test_gates(self):
        size, gates = dock_rank.links("pinched")
        for bit, gate in enumerate(gates):
            self.assertEqual(dock_rank.signature(gate), ((1, 2, 1), bit))
        for pair in combinations(range(size), 2):
            watch = sum(1 << i for i in pair)
            def profile(gate):
                return Counter((f.bit_count(), f & watch) for f in gate)
            self.assertEqual(profile(gates[0]), profile(gates[1]))
        graph = paired_board()
        for i in range(5):
            best = dock_rank.shortest(graph, ("s", i))
            for j in range(6):
                self.assertEqual(best["t", j], (22, 86400**2))

    def test_blocks(self):
        cols = [tuple(map(int, c)) for c in zip(*BLOCK)]
        masks = tuple(sum(b << i for i, b in enumerate(c)) for c in cols)
        self.assertEqual(len(span(cols)), 5)
        self.assertEqual(len(span(tuple(1+x for x in c) for c in cols)), 5)
        self.assertFalse(marks(6, masks, 6))
        self.assertEqual(len(set(masks)), 6)
        self.assertTrue(all(sum(c) == 3 for c in cols))
        self.assertTrue(all(r.count("1") >= 2 for r in BLOCK))
        null = (1, -2, 1, 1, -2, 1)
        for c in cols:
            active = [w for w, x in zip(null, c) if x]
            self.assertEqual(sorted(active), [-2, 1, 1])
        for row in BLOCK:
            self.assertEqual(row[:3].count("1"), row[3:].count("1"))
        positive = [(0, 2), (1, 1), (2, 3), (3, 0), (5, 5)]
        self.assertTrue(all(BLOCK[i][j] == "1" for i, j in positive))
        for (i, j), (r, s) in combinations(positive, 2):
            self.assertIn("0", (BLOCK[i][s], BLOCK[r][j]))

    def test_small_sides(self):
        for n in (2, 3):
            self.assertEqual(census(n), (0, 0, set()))
        self.assertEqual(census(4), (96, 11, set()))
        if FULL:
            exceptions = {min(images(5, c)) for c in (GAME, tuple(31-x for x in GAME))}
            self.assertEqual(len(exceptions), 2)
            self.assertEqual(census(5), (59570, 815, exceptions))


FULL = False
if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()
