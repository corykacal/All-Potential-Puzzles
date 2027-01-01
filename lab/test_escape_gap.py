"""Six hidden sliders, finite exact projection checks for escape_gap.md."""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import unittest


LEVELS = 4
BITS = 12
T, X, Y, D1, D2, L1, H1, L2, H2 = range(9)
DATA = (D1, D2)
BANDS = ((L1, H1), (L2, H2))
EDGES = [(D1, D2), (L1, H2), (L2, H1)]
for d, pair in zip(DATA, BANDS):
    EDGES.extend((d, u) for u in (X, Y, *pair))
    EDGES.extend((g, u) for g in pair for u in (T, X, Y))


def settings():
    """A prefix of length three followed by all zeros or all ones."""
    for head in product((0, 1), repeat=3):
        for tail in (0, 1):
            bits = head + (tail,)*(BITS-len(head))
            t = sum(F(v, 2**(j+1)) for j, v in enumerate(head, 1)) + F(tail, 16)
            odd = F(head[0], 4)+F(head[2], 16)+F(tail, 48)
            base = F(1, 3) + sum(F(v, 4**j) for j, v in enumerate(head, 1)) + F(tail, 192)
            yield bits, t, odd, base


def address(x, odd, i):
    return (x+1-F(i, 7)+odd)/2


def code(bits, r, left):
    """Prefix ranks suffice when all distinct sampled addresses separate."""
    u = r*(2**BITS)
    v = int(u)-int(left)
    assert not left or u == int(u)
    return sum((2*((v >> k) & 1)+bit)*4**k
               for k, bit in enumerate(reversed(bits)))


def cuts(odd):
    table = {}
    for i, level in product((1, 2), range(1, LEVELS+1)):
        for j in range(1, 2**level, 2):
            x = F(j, 2**(level-1))-1+F(i, 7)-odd
            if 0 < x < F(1, 2):
                assert x not in table
                table[x] = i, level
    return table


def legs():
    """Sample all coded endpoints. Each pause consists of five axis moves."""
    known = {}
    for bits, t, odd, base in settings():
        jumps = cuts(odd)
        for x in sorted(set(jumps).union(F(k, 8) for k in range(5))):
            data = []
            for i in (1, 2):
                r = address(x, odd, i)
                left = x in jumps and jumps[x][0] == i
                d = code(bits, r, left)
                assert known.setdefault((i, d), (bits, x, left)) == (bits, x, left)
                data.append(d)
            row = [t, x, t+x, *data, base, base, base, base]
            if x not in jumps:
                yield tuple(row), tuple(row)
                continue
            i, level = jumps[x]
            center = F(1, 3)+sum(F(bit, 4**j) for j, bit in enumerate(bits[:level], 1))
            gap = F(1, 2*4**level)
            low, high = BANDS[i-1]
            d = code(bits, address(x, odd, i), False)
            assert known.setdefault((i, d), (bits, x, False)) == (bits, x, False)
            assert center-gap < base < center+gap and d > data[i-1]
            for label, target in [(low, center-gap), (high, center+gap),
                                  (DATA[i-1], d), (high, base), (low, base)]:
                old = tuple(row)
                row[label] = target
                yield old, tuple(row)


def relations():
    """Refine each sampled axis at every endpoint and each open cell."""
    moves = list(legs())
    domains = {}
    for j in range(9):
        a = sorted({point[j] for move in moves for point in move})
        domains[j] = sorted(a + [F(v+w, 2) for v, w in zip(a, a[1:])])
    tables = defaultdict(lambda: defaultdict(set))
    for a, b in moves:
        changed = [j for j in range(9) if a[j] != b[j]]
        assert len(changed) <= 1
        col = changed[0] if changed else X
        lo, hi = sorted((a[col], b[col]))
        grid = domains[col]
        row = list(a)
        for value in grid[bisect_left(grid, lo):bisect_right(grid, hi)]:
            row[col] = value
            for i, j in EDGES:
                tables[i, j][row[i]].add(row[j])
                tables[j, i][row[j]].add(row[i])
    return tables


def joins(tables):
    """Join all binary projections with independent witnesses per edge."""
    order = (D1, D2, X, Y, L1, H1, L2, H2, T)
    edges = set(tables)
    row = [None]*9
    first = set(tables[D1, X])

    def search(depth):
        if depth == len(order):
            yield tuple(row)
            return
        j = order[depth]
        possible = [tables[i, j].get(row[i], set()) for i in order[:depth] if (i, j) in edges]
        for v in (set.intersection(*possible) if possible else first):
            row[j] = v
            yield from search(depth+1)
    yield from search(0)


class Escape(unittest.TestCase):
    def test_arithmetic(self):
        # After clearing dyadics, the orbit of 1/7 or 2/7 under times four
        # reaches the middle third, impossible for a balanced tail.
        for n in (1, 2):
            self.assertTrue(any(7 < 3*((n*4**k) % 7) < 14 for k in range(3)))
        split_x, split_y = defaultdict(set), defaultdict(set)
        for bits, t, odd, base in settings():
            travel = F(0)
            for x, (i, level) in cuts(odd).items():
                split_x[i].add(x)
                split_y[i].add(x+t)
                travel += F(2, 4**level)
                self.assertEqual(address(x, odd, i).denominator, 2**level)
            self.assertLess(travel, 2)
        self.assertTrue(split_x[1].isdisjoint(split_x[2]))
        self.assertTrue(split_y[1].isdisjoint(split_y[2]))

    def test_all_joins(self):
        tables = relations()
        visible = set()
        count = 0
        for pose in joins(tables):
            count += 1
            self.assertEqual(pose[Y], pose[X]+pose[T])
            visible.add(pose[:3])
        self.assertEqual(visible, {a[:3] for a, b in legs()})
        self.assertEqual((len(EDGES), len(visible), count), (23, 173, 69945))

    def test_independent_negative(self):
        # Two regular codes at t=1/8. If their mutual test is removed,
        # the first can borrow a false y at t=3/16 and the second a false
        # x at t=0. Both borrowed values occur strictly inside a jump.
        tables = relations()
        bits = (0, 1)+(0,)*(BITS-2)
        d1 = code(bits, F(4, 7), False)
        d2 = code(bits, F(3, 7), False)
        row = (F(1, 8), F(2, 7), F(15, 56), d1, d2, *([F(19, 48)]*4))
        self.assertNotEqual(row[Y], row[X]+row[T])
        bad = [(i, j) for i, j in EDGES if row[j] not in tables[i, j][row[i]]]
        self.assertEqual(bad, [(D1, D2)])
        for col, visible, t in ((D1, Y, F(3, 16)), (D2, X, F(0))):
            self.assertTrue(any(a[T] == t and a[visible] == row[visible]
                                and a[col] < row[col] < b[col] for a, b in legs()))


if __name__ == "__main__":
    unittest.main()
