"""Test the periodic table decoder without reducing exponents before replay."""
from itertools import permutations
import unittest

if __package__:
    from .power_tape import compile_tape
    from .test_power_tape import check, probe, join, repeat
else:
    from power_tape import compile_tape
    from test_power_tape import check, probe, join, repeat


def integer(i):
    return i//2 if i % 2 == 0 else -(i+1)//2


def shift(d, j):
    return tuple((x+j) % d for x in range(d))


class PeriodicTests(unittest.TestCase):
    def test_small(self):
        for n in range(1, 7):
            requests = list(permutations(range(3)))[:n]
            tape = compile_tape(requests, periodic=True)
            self.assertEqual(tape.slots, 216*n*n)
            check(self, tape, requests)
            x, y = tape.rows()
            for p in (x, y, join(x, y)):
                self.assertEqual(repeat(p, 6*n), tuple(range(tape.slots)))
            for i in range(2*n, 3*n):
                op = probe(x, y, 6*i+3)
                result = join(op, op)
                image = requests[i % n]
                self.assertEqual(result[:6], tuple(2*image[k//2]+k%2 for k in range(6)))
                self.assertTrue(all(result[k] == k for k in range(6, len(x))))

    def test_integer_labels(self):
        # The very same address realizes one integer in all these projections.
        for d in (2, 3, 5, 7):
            labels = [shift(d, integer(i)) for i in range(2*d)]
            tape = compile_tape(labels, periodic=True)
            for i in range(45):
                actual = tuple(tape.run(6*i+3, 2*j)//2 for j in range(d))
                self.assertEqual(actual, shift(d, integer(i)))

    def test_two_independent_dials(self):
        # All 2*3 residue pairs occur, with no unintended effects.
        tables = [compile_tape([shift(d, i) for i in range(d)], periodic=True)
                  for d in (2, 3)]
        outcomes = {tuple(tape.run(6*i+3, 0)//2 for tape in tables) for i in range(6)}
        self.assertEqual(len(outcomes), 6)


if __name__ == "__main__":
    unittest.main()
