"""Seven-slot scan bounds in research/words/three_scans.md. No external packages."""
from array import array
from itertools import permutations, product
import sys
import unittest


EIGHT = ("60173542", "04376251", "13572064")
FOUR = ("1234560", "1365024", "2061345", "6035214")
FIVE = ("1234560", "1264035", "4065213", "3456012", "3406521")
SIX = ("1234560", "3461205", "2360145", "6045312", "1352640", "6051234")
LOSSES = (2, 4, 5, 6)
HOME = bytes(range(7))
PAD = bytes(256 - 7)


def then(p, q):
    """Slot i goes to q[p[i]]. bytes.translate needs a 256-entry lookup."""
    return p.translate(q + PAD)


def power(row, n):
    out = HOME
    for _ in range(n):
        out = then(out, row)
    return out


def powers(tour):
    """All seven powers of the cycle visiting the slots in tour order."""
    return tuple(bytes(tour[(tour.index(i) + n) % 7] for i in HOME)
                 for n in HOME)


def evaluate(rows, n):
    out = HOME
    for row in rows:
        out = then(out, row[n])
    return out


class CycleSearch:
    """Match products of two final rows at lengths 1 and 3 simultaneously."""

    def __init__(self):
        self.cycles = tuple(powers((0,) + t) for t in permutations(range(1, 7)))
        self.inverse = {bytes(p): bytes(p.index(i) for i in HOME)
                        for p in permutations(HOME)}
        self.head = {}
        self.previous = array('i')
        for d, e in product(self.cycles, repeat=2):
            key = then(d[1], e[1]) + then(d[3], e[3])
            # Keep every matching pair in a chain. Its index in product order
            # recovers both rows without storing half a million tuples.
            self.previous.append(self.head.get(key, -1))
            self.head[key] = len(self.previous) - 1

    def candidates(self, scans, extra=None):
        # Conjugate the first row to the standard cycle. Optionally pin a
        # second row for a partial six-scan search, never for lower bounds.
        fixed = (self.cycles[0],)
        if extra is not None:
            fixed += (self.cycles[extra],)
        for block in product(self.cycles, repeat=scans - len(fixed) - 2):
            prefix = fixed + block
            key = self.inverse[evaluate(prefix, 1)] + self.inverse[evaluate(prefix, 3)]
            index = self.head.get(key, -1)
            while index != -1:
                d, e = divmod(index, len(self.cycles))
                yield prefix + (self.cycles[d], self.cycles[e])
                index = self.previous[index]


def involutions(rows):
    for n in LOSSES:
        p = evaluate(rows, n)
        if p == HOME or then(p, p) != HOME:
            return False
    return True


class SevenCycles(unittest.TestCase):
    def test_minimum_group_on_seven_slots(self):
        rows = [bytes(map(int, row)) for row in FIVE]
        for row in rows:
            self.assertEqual(sorted(row), list(HOME))
            self.assertEqual(power(row, 7), HOME)
        group = {HOME}
        pending = [HOME]
        for p in pending:
            for row in rows:
                q = then(p, row)
                if q not in group:
                    group.add(q)
                    pending.append(q)
        self.assertEqual(len(group), 168)
        for n, order in enumerate((1, 1, 7, 1, 3, 3, 4)):
            out = HOME
            for row in rows:
                out = then(out, power(row, n))
            self.assertEqual(next(j for j in range(1, 8) if power(out, j) == HOME), order)

    def test_chronological_moves(self):
        # Direct replay independent of the search representation.
        for rows, order in ((EIGHT, 2), (FOUR, 3), (SIX, 2)):
            home = list(range(len(rows[0])))
            for row in rows:
                self.assertEqual(sorted(map(int, row)), home)
                for i in home:
                    j = i
                    for _ in range(7):
                        j = int(row[j])
                    self.assertEqual(i, j)
            for n in range(7):
                out = home.copy()
                for row in rows:
                    for _ in range(n):
                        out = [int(row[i]) for i in out]
                self.assertEqual(out != home, n in LOSSES)
                repeated = home.copy()
                for _ in range(order):
                    repeated = [out[i] for i in repeated]
                self.assertEqual(repeated, home)

    def test_exhaustion(self):
        search = CycleSearch()
        self.assertEqual(len({p[1] for p in search.cycles}), 720)
        for scans, expected in ((3, 5), (4, 1809), (5, 70612)):
            count = 0
            for rows in search.candidates(scans):
                count += 1
                if scans == 3:
                    self.assertEqual(evaluate(rows, 2), HOME)
                self.assertFalse(involutions(rows))
            self.assertEqual(count, expected)


if __name__ == "__main__":
    if sys.argv[1:] == ["--discover"]:
        # Fix a second row (3461205) and rediscover the four-row suffix.
        for rows in CycleSearch().candidates(6, extra=247):
            if involutions(rows):
                print(*(''.join(map(str, row[1])) for row in rows))
                break
        else:
            raise RuntimeError("No six-scan witness in the selected slice")
    else:
        unittest.main()
