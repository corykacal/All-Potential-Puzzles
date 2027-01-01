"""Shift register viability and a direct numerical test of the ramp estimate."""
from fractions import Fraction as F
import sys
import unittest

FULL = '--full' in sys.argv
if FULL:
    sys.argv.remove('--full')

if __package__:
    from .convex_words import simplex
else:
    from convex_words import simplex


def feasible(n, horizon):
    """R imposes 0<=a,b<=1 and b[0]=2*a[0], as in viability_prior.md."""
    samples = [0]*6+[F(3, 4)]*2+[0, F(1, 4*2**n)]+[0]*7
    rows = []

    def add(terms, limit):
        row = [0]*horizon
        for j, c in terms:
            if j < 17:
                limit -= c*samples[j]
            else:
                row[j-17] += c
                limit += 2*c  # shifted control = u + 2
        rows.append((row, limit))

    for i in range(horizon):
        add([(17+i, 1)], 4)
    for i in range(horizon+1):
        for s in (-1, 1):
            add([(i, s)], 1)
            add([(i+9, s), (i, -4*s)], 3)
            add([(i+11, s), (i, -4*s), (i+1, -4*s)], 5)
            relax = [(i+8, 64*s)]
            for j in (*range(i, i+8), *range(i+9, i+17)):
                add([(j, 4*s)] + relax, 65)
                add([(j, -4*s)] + relax, 64)
            for d in (-1, 1):
                add([(i, -8*d*s), (i+9, 4*d*s)] + relax, 64)
    return simplex(rows, [0]*horizon) is not None


class ViabilityTests(unittest.TestCase):
    def test_scalar_alignment(self):
        for n in range(3 if FULL else 1):
            self.assertTrue(feasible(n, 8+9*n))
            self.assertFalse(feasible(n, 9+9*n))

    def test_shrinkage(self):
        q = F(8, 9)
        for j in range(1, 13):
            weights = [q**max(0, j-i//17) for i in range(17*j+17)]
            self.assertEqual(set(weights[:17]), {q**j})
            self.assertEqual(set(weights[-17:]), {1})
            for start in range(17*j+1):
                window = weights[start:start+17]
                self.assertLessEqual(2*(max(window)-min(window)), min(window)/4)


if __name__ == '__main__':
    unittest.main()
