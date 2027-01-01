"""Compare exact V prefix tables with direct path enumeration."""
from itertools import product
import unittest

if __package__:
    from . import fixed_v as v, run_fork as fork
else:
    import fixed_v as v
    import run_fork as fork


def runs(rows, initial, final, word):
    active = list(initial)
    for a in word:
        active = [t for s in active for t in rows[a][s]]
    return sum(s in final for s in active)


class RunFork(unittest.TestCase):
    def test_linear_ambiguity(self):
        # Two different edges can leave the loop, even on the last letter.
        rows = {'a': ((0, 1, 1), (1,))}
        both = {0, 1}
        device = fork.compile_nfa(rows, {0}, both, both)
        for n in (0, 1, 3):
            w = 'a'*n
            expected = runs(rows, both, both, w)
            self.assertEqual(expected, 2+2*n)
            moved = {(a, b) for a, b in v.table(device.probe(w)) if a != b}
            self.assertEqual(len(moved), 4*expected)
            self.assertEqual(moved, {(b, a) for a, b in moved})
            self.assertTrue(all(a.endswith('0') for a, _ in moved))

    def test_reading_and_dead(self):
        rows = {'a': ((0, 1), (2,), ()), 'b': ((), (0,), (2,))}
        device = fork.compile_nfa(rows, {0, 1}, {0}, {2})
        for w in ('', 'b', 'aa', 'aab'):
            self.assertEqual(device.count(w), runs(rows, {0}, {2}, w))
        self.assertEqual(v.table(device.probe('b')), (('', ''),))

    def test_last(self):
        device = fork.nth_last(3)
        for w in ('00', '0100', '1011'):
            self.assertEqual(device.count(w), int(len(w) >= 3 and w[-3] == '1'))

    def test_normalize(self):
        # A bounded merge (parallel exits) before a choice of loop exit.
        rows = {'a': ((1, 1), (1, 2), (2,)), 'b': ((1,), (1,), (2,))}
        first, last = {0}, {2}
        norm, left, starts, ends = fork.normalize(rows, first, last)
        device = fork.compile_nfa(norm, left, starts, ends)
        for n in range(7):
            for w in product(rows, repeat=n):
                self.assertEqual(runs(rows, first, last, w), runs(norm, starts, ends, w))
        self.assertEqual(device.count('aaa'), 4)
        for bad in [((0, 1), (1, 2), (2,)), ((0, 0),), ((0, 1), (0, 1))]:
            with self.assertRaisesRegex(ValueError, 'Superlinear'):
                fork.normalize({'a': bad}, {0}, {len(bad)-1})
        empty = fork.compile_nfa(*fork.normalize({'a': ((0, 0),)}, {0}, set()))
        self.assertEqual(empty.count('aa'), 0)

    def test_two_state_census(self):
        passed = 0
        for d in product(((), (0,), (1,), (0, 1)), repeat=4):
            rows = {'a': d[:2], 'b': d[2:]}
            try:
                norm, _, starts, ends = fork.normalize(rows, {0}, {1})
            except ValueError:
                # Both states are useful, with two distinct return paths
                # on a common short word. Iteration alone proves exponential growth.
                self.assertTrue(1 in d[0] or 1 in d[2])
                self.assertTrue(any(runs(rows, {s}, {s}, w) > 1
                                    for s in (0, 1) for k in range(1, 4)
                                    for w in product(rows, repeat=k)))
                continue
            passed += 1
            for n in range(6):
                for w in product(rows, repeat=n):
                    self.assertEqual(runs(rows, {0}, {1}, w), runs(norm, starts, ends, w))
        self.assertEqual(passed, 147)

    def test_errors(self):
        for row, reading in [(((1,), (1,)), {0, 1}),  # merge in R
                             (((1,), (0,)), {0}),     # W to R
                             (((0, 1), ()), set()),   # branch in W
                             (((-1,), ()), {0})]:
            with self.assertRaises(ValueError):
                fork.compile_nfa({'a': row}, reading, {0}, {1})


if __name__ == '__main__':
    unittest.main()
