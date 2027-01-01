"""Five-state projected control plus three one-sided checks. No external solver."""
from fractions import Fraction as Q
import unittest

if __package__:
    from .convex_words import simplex
else:
    from convex_words import simplex


def actions():
    # B = min(0, 5v-w), outputs (2w-8v, max(0,5v-w), w).
    common = (16, 80, 16, 16)
    for i, choices in enumerate([[(0, 0), (5, -1)], [(-8, 2), (-3, 1)],
                                 [(5, -1)], [(0, 1), (5, 0)]]):
        for v, w in choices:
            yield i, tuple(c+d for c, d in zip(common, (-v-w, 0, v, w)))


ROWS = tuple(actions())


def horizon(t, u, n, guarded=True):
    """Unroll n genuine continuations. Stored X = x+1. Allow checker slack."""
    size = 15*n+9  # 8 coordinates, 7 weights, final state and a launch guess
    g = size-1
    rows = []

    def le(terms, b, eq=False):
        line = [0]*size
        for i, c in terms:
            line[i] += c
        rows.append((line, b))
        if eq:
            rows.append(([-v for v in line], -b))

    le([(g, 1)], 1)
    for j in range(3):
        le([(j, 8), (4, 1), (g, -1)], 8 + ((1-t) if j == 2 else 0), True)
    le([(5, 5), (g, -4)], 10*t, True)
    le([(6, 5), (4, -4)], 5, True)
    le([(7, 1)], u, True)

    for k in range(n+1):
        h = 15*k
        for j in (0, 1, 2):
            le([(h+j, 1)], 2)
        le([(h+3, -16)], -9)  # gamma = 9/16
        le([(h+3, 1), (h+4, 1)], 1)
        le([(h+5, 1)], 2)
        le([(h+6, 1)], 50)
        le([(h+7, 1)], 1)
        if k == n:
            break
        if guarded:
            le([(h, -2)], -1)
        le([(h+5, 1), (h+6, -1), (h+7, -1)], 0)
        le([(h+5, 1), (h+20, -5)], 0)
        le([(h+6, -1), (h+21, 25)], 0)
        le([(h+7, -1), (h+22, 1)], 0)
        le([(h+8+j, 1) for j in range(7)], 1, True)
        for l in (1, 2):
            le([(h+2+l, -128)] +
               [(h+8+j, a[l]) for j, (_, a) in enumerate(ROWS)], 0, True)
            le([(h+17+l, -1)] +
               [(h+8+j, int(i == l)) for j, (i, _) in enumerate(ROWS)], 0, True)
        d = [(h+8+j, a[3]-int(i == 3)) for j, (i, a) in enumerate(ROWS)]
        for i, a in ROWS:
            rule = [(h+15+i % 3, 2)] + [(h+j % 3, -2*c) for j, c in enumerate(a)]
            le(rule+d, a[3]-254-int(i == 3))
    return simplex(rows, [0]*size) is not None


class TestGuard(unittest.TestCase):
    def test_update(self):
        for i, a in ROWS:
            self.assertTrue(sum(a) == 128 and min(a) > 0 and 16*a[1] > 9*128)
        for k in range(1, 8):
            v = (1-Q(1, 5**k))/4
            for j in range(k+3):
                p = [min(v*a[2]+a[3] for i, a in ROWS if i == l) for l in range(4)]
                self.assertEqual(p[1]-p[0], 2-8*v)
                self.assertEqual(p[3]-p[0], 1)
                self.assertEqual(p[2]-p[0], max(0, 5*v-1))
                self.assertEqual(p[1]-p[0] == 2, j >= k)
                v = p[2]-p[0]

    def test_exact_horizon(self):
        for n in (1, 2):
            t = Q(1, 5**n)
            self.assertTrue(horizon(t, t*t, n+1))
            self.assertFalse(horizon(t, t*t, n+2))
            self.assertTrue(horizon(t, t*t, n+2, False))


if __name__ == '__main__':
    unittest.main()
