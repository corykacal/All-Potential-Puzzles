"""Audit shortest witnesses and count labelled binary machines for branch_dfa.md."""
from itertools import product
import unittest

if __package__:
    from .branch_slots import compile_kit
else:
    from branch_slots import compile_kit


def witness(k):
    if k == 1:
        return ((1, 1),), (0, 1)
    s = 0
    while k+s > 2**(s+1):
        s += 1
    # State 0 is external, followed by constants, then each pair in bit order.
    used = [(1, 0), (0, 2**s-1)]
    pairs = [(bit, i if bit == 0 else i+1) for i in range(s) for bit in (0, 1)]
    spare = [c for c in product(range(2), range(2**s)) if c not in used+pairs]
    codes = used + spare[:k-s-2] + pairs
    base = k-s+1
    rows = [(1,)+(i,)*len(codes) for i in range(1, base)]
    for i in range(s):
        rows.append((1,)+tuple(base+2*i+((v >> i) & 1) for _, v in codes))
    return tuple(rows), (0,)+tuple(a for a, _ in codes)


def minimal(rows, win):
    n = len(win)
    seen = {0}
    for _ in range(n):
        seen |= {row[v] for row in rows for v in seen}
    if len(seen) < n:
        return False
    labels = win
    for _ in range(n):
        keys = [(labels[i], *(labels[row[i]] for row in rows)) for i in range(n)]
        new = tuple(keys.index(key) for key in keys)
        if len(set(new)) == len(set(labels)):
            return len(set(labels)) == n
        labels = new
    raise AssertionError('partition did not stabilize')


class BranchDFA(unittest.TestCase):
    def test_witness(self):
        for k in range(1, 65):
            rows, win = witness(k)
            self.assertTrue(minimal(rows, win))
            # Every internal arrival has a single letter and the start
            # contributes at least one more arrival with that letter.
            owners = [set() for _ in win]
            for a, row in enumerate(rows):
                for y in row[1:]:
                    owners[y].add(a)
            self.assertFalse(owners[0])
            self.assertTrue(all(len(s) == 1 for s in owners[1:]))
            self.assertIn(0, owners[rows[0][0]])
            self.assertIsNotNone(compile_kit(rows, k+1))

    def test_census(self):
        # With three states, a two-letter obstruction must use exactly
        # the two noninitial states, each receiving its own constant letter.
        total = hard = 0
        for rows in product(product(range(3), repeat=3), repeat=2):
            x, y = rows
            sink = (x[1] == x[2] and y[1] == y[2] and {x[1], y[1]} == {1, 2}
                    and (x[0] == x[1] or y[0] == y[1]))
            count = sum(minimal(rows, bits) for bits in product(range(2), repeat=3))
            if count:
                self.assertEqual(compile_kit(rows, 2, budget=40) is None, sink)
                total += count
                hard += count * sink
        self.assertEqual((total, hard), (2056, 24))


if __name__ == '__main__':
    unittest.main()
