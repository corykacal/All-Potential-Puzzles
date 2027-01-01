"""Assembly Memory. Run python -B lab/test_assembly_memory.py."""

from collections import deque
from itertools import combinations, product
import unittest


GAP = 2


def gaps_and_word(weights, bits, holes=()):
    row = []
    for i, size in enumerate(weights):
        row.extend([bits[i]] * size)
        row.append(holes[i] if holes else GAP)
    return tuple(row)


def search(start, typ, limit, locked=frozenset()):
    """Legal strokes in real seat order. typ[i] is the short/tall piece assigned to seat i."""
    count = len(start)
    price = {start: 0}
    queue = deque([start])
    while queue:
        row = queue.popleft()
        can_lift = row.count(GAP) < limit
        for i, h in enumerate(row):
            if i in locked:
                continue
            if h == GAP:
                left, right = row[i-1], row[(i+1) % count]
                allowed = (bit for bit in (0, 1)
                           if left in (GAP, bit ^ typ[i-1]) and right in (GAP, bit ^ typ[i]))
            elif can_lift:
                allowed = (GAP,)
            else:
                continue
            for bit in allowed:
                child = row[:i] + (bit,) + row[i+1:]
                if child not in price:
                    price[child] = price[row] + 1
                    queue.append(child)
    return price


def cost(weights, differences, spare):
    rank = len(weights)
    sets = {differences[i] for i in range(rank) if differences[i-1] == differences[i]}
    if not spare and not sets:
        return None
    return min(rank + 2 * sum(w for w, bit in zip(weights, differences) if bit != target)
               + 2 * (not spare and target not in sets)
               for target in set(differences))


def all_bits(r):
    return product((0, 1), repeat=r)


def compositions(n, r):
    for cuts in combinations(range(1, n), r-1):
        marks = (0,) + cuts + (n,)
        yield tuple(b-a for a, b in zip(marks, marks[1:]))


def transfer(weights, target):
    # Incoming bore of each gap copies the run before it. Tall wedges invert on departure.
    types = tuple(a ^ b for a, b in zip(target, target[1:] + target[:1]))
    return gaps_and_word(weights, (0,) * len(target), types), gaps_and_word(weights, target, target)


class AssemblyMemory(unittest.TestCase):
    def test_prices_and_reachability(self):
        # Global inversion exchanges the two final orientations and preserves every stroke.
        for n in range(6, 11):
            for r in range(3, n // 2 + 1):
                for w in compositions(n-r, r):
                    poses = {x: gaps_and_word(w, x) for x in all_bits(r)}
                    for extra in (0, 1):
                        verdicts = {x: [] for x in poses}
                        for suffix in all_bits(r-1):
                            y = (0,) + suffix
                            typ, end = transfer(w, y)
                            a = search(end, typ, r+extra)
                            for x, handoff in poses.items():
                                other = poses[tuple(bit ^ 1 for bit in x)]
                                answers = [a[row] for row in (handoff, other) if row in a]
                                got = min(answers, default=None)
                                diff = tuple(u ^ v for u, v in zip(x, y))
                                self.assertEqual(got, cost(w, diff, extra), (w, x, y, extra))
                                verdicts[x].append(bool(answers))
                        self.assertEqual(len({tuple(row) for row in verdicts.values()}),
                                         1 if extra or r % 2 else 2**(r-1))

    def test_locked_gaps(self):
        for w in ((1, 1, 1), (2, 1, 2, 1), (3, 1, 2, 2), (1, 1, 2, 1, 1)):
            r = len(w)
            poses = {x: gaps_and_word(w, x) for x in all_bits(r)}
            gaps = {i for i, a in enumerate(next(iter(poses.values()))) if a == GAP}
            for extra in (0, 1, 2):
                menus = set()
                for x, start in poses.items():
                    moves = search(start, (0,)*len(start), r+extra, gaps)
                    possible = {z for z in poses if poses[z] in moves}
                    fixed = {i for i, size in enumerate(w) if min(size, 2) > extra}
                    self.assertEqual(possible, {z for z in poses if all(x[i] == z[i] for i in fixed)})
                    menus.add(frozenset(tuple(a ^ b for a, b in zip(z, z[1:]+z[:1]))
                                        for z in possible))
                self.assertEqual(len(menus), 2 ** max(0, len(fixed)-1))

    def test_thirteen_seats(self):
        row = gaps_and_word((2, 1, 3, 1, 1), (0, 1, 0, 1, 1))
        for vacancies, answer in ((5, 13), (6, 11)):
            self.assertEqual(search(row, (0,)*13, vacancies)[(0,)*13], answer)

    def test_budget_memory(self):
        # All response rows, without the period argument, on small weighted puzzles.
        for k in range(3, 7):
            for m in range(1, 4):
                weights = (m+1,) * k + (1,) * m
                size = 1 << (k+m-1)
                mass = [sum(w for i, w in enumerate(weights) if (shift >> i) & 1)
                        for shift in range(size)]
                price = [min(x, sum(weights)-x) for x in mass]
                for b in range((k//2) * (m+1)):
                    rows = {bytes(price[i ^ j] <= b for j in range(size)) for i in range(size)}
                    bits = k-1 if b % (m+1) == m else k+m-1
                    self.assertEqual(len(rows), 2**bits, (k, m, b))


if __name__ == "__main__":
    unittest.main()
