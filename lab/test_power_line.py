"""Compare the progression criterion and one-pass obstruction with actual moves."""
from itertools import combinations, permutations
import unittest

if __package__:
    from . import power_line as pl
    from .test_power_tape import check, probe, join
else:
    import power_line as pl
    from test_power_tape import check, probe, join


class LineTests(unittest.TestCase):
    def test_all_layouts(self):
        count = 0
        for n in range(1, 6):
            for labels in combinations(range(7), n):
                count += 1
                tape = pl.compile_line([(1, 0)]*n, labels)
                x, y = tape.rows()
                observed = set()
                for d in tape.addresses:
                    block = probe(x, y, d)
                    result = join(block, block)
                    self.assertEqual(result[:4], (2, 3, 0, 1))
                    observed.update((d, i//4) for i, j in enumerate(result) if i >= 4 and j != i)
                self.assertEqual(set(pl.failures(tape)), observed)
                self.assertEqual(bool(observed), any(a+c == 2*b
                                                     for a, b, c in combinations(labels, 3)))
        self.assertEqual(count, 119)

    def test_interference(self):
        labels = (0, 1, 2)
        bad = pl.compile_line([(1, 0)]*3, labels)
        self.assertEqual(set(pl.failures(bad)), {(9, 7), (9, 28)})
        targets = [(0, 1, 2), (1, 0, 2), (0, 2, 1)]
        # The right reflection of an identity is still active.
        line = pl.compile_line(targets, labels)
        x, y = line.rows()
        predicted = set(pl.failures(line))
        block = probe(x, y, 9)
        self.assertEqual(predicted, {(9, i//6) for i, j in enumerate(join(block, block))
                                     if i >= 6 and j != i})

    def test_full_tables(self):
        targets = list(permutations(range(3)))
        tape = pl.compile_line(targets)
        check(self, tape, targets, True)
        x, y = tape.rows()
        for d in tape.addresses:
            for e in tape.addresses:
                block = probe(x, y, e)
                cell = (1-2*d) % tape.cells
                moved = any(block[i] != i for i in range(6*cell, 6*cell+6))
                self.assertEqual(moved, d == e)

    def test_address_constructors(self):
        for f in (pl.ternary, pl.sphere):
            for n in (1, 2, 3, 5, 9, 34, 79, 512):
                s = f(n)
                self.assertEqual(len(s), n)
                self.assertEqual(tuple(sorted(set(s))), s)
                present = set(s)
                self.assertFalse(any(2*b-a in present for a, b in combinations(s, 2)))
            for bad in (0, -2, 3.5):
                with self.assertRaises(ValueError):
                    f(bad)
        with self.assertRaises(ValueError):
            pl.compile_line([(0,)]*2, (0, 0))


if __name__ == "__main__":
    unittest.main()
