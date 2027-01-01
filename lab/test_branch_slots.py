"""Exhaustive small branch counts and replay on the coordinate tracks."""
import unittest
from itertools import product

if __package__:
    from .branch_slots import compile_kit, worst
    from .lane_plate import strokes
else:
    from branch_slots import compile_kit, worst
    from lane_plate import strokes


def direct_min(rows, widths, cap):
    """Enumerate copy counts of positive total up to cap with no fixed point steps."""
    n = len(rows[0])
    feasible = []
    for m in product(range(1, cap-n+2), repeat=n):
        if sum(m) <= cap and all(
            sum(m[v] for v, w in enumerate(row) if w == target) <= b*m[target]
            for target in range(n) for row, b in zip(rows, widths)
        ):
            feasible.append(m)
    return min(feasible, key=sum, default=None)


class BranchSlots(unittest.TestCase):
    def test_exhaustive(self):
        for rows in product(product(range(3), repeat=3), repeat=2):
            for widths in [(1, 2), (2, 2), (2, 3)]:
                kit = compile_kit(rows, widths, budget=6)
                actual = tuple(kit.visible.count(i) for i in range(3)) if kit else None
                self.assertEqual(actual, direct_min(rows, widths, 6))

    def test_extremes(self):
        for n, k in product(range(1, 10), range(1, 7)):
            rows = tuple((a%n,)*n for a in range(k))
            for b in range(1, n+2):
                kit = compile_kit(rows, b, budget=n*(k+1))
                size = len(kit.visible) if kit else None
                self.assertEqual(size, worst(n, k, b))
                if b < min(n, k+1):
                    self.assertIsNone(kit)
                elif b >= n:
                    self.assertEqual(size, n)
                else:
                    self.assertEqual(size, n-k+k*((n-k+b-k-1)//(b-k)))
        self.assertEqual(worst(3, 3, (6, 3, 2)), 6)
        self.assertEqual(worst(4, 3, (6, 3, 2)), None)

    def test_unequal(self):
        for n in range(1, 7):
            for widths in product(range(1, 5), repeat=3):
                # Order of reset targets depends only on the width ranking.
                rows = [None]*3
                for v, a in enumerate(sorted(range(3), key=widths.__getitem__)):
                    rows[a] = (v%n,)*n
                bound = worst(n, 3, widths)
                kit = compile_kit(rows, widths, budget=bound or 40)
                self.assertEqual(len(kit.visible) if kit else None, bound)

    def test_physical_rows(self):
        for rows in [((0,)*4, (1,)*4), ((1, 1, None, 2), (0, 2, 1, 2))]:
            kit = compile_kit(rows, (2, 3))
            paths = strokes(kit.tracks())
            offset = 0
            for row, bank in zip(rows, kit.branches):
                for i, v in enumerate(kit.visible):
                    targets = [paths.get(2*(offset+b), {}).get(i+1)
                               for b in range(len(bank))]
                    outputs = [kit.visible[j-1] for j in targets if j is not None]
                    self.assertEqual(outputs, [] if row[v] is None else [row[v]])
                offset += len(bank)

    def test_budget(self):
        rows = ((0,)*4, (1,)*4)
        with self.assertRaises(ValueError):
            compile_kit(rows, 2)
        self.assertEqual(len(compile_kit(rows).visible), 6)
        self.assertIsNone(compile_kit(rows, 3, 5))
        with self.assertRaises(ValueError):
            compile_kit(rows, (2, 0))


if __name__ == '__main__':
    unittest.main()
