"""Exact small checks for the two dimension bounds in loose_dimension.md."""
from fractions import Fraction as Q
from itertools import product, combinations
import unittest


# Faces of a square triangulated by its AC diagonal, and one isolated point.
FACES = sorted({frozenset(s) for t in ('ABC', 'ACD', 'E')
                for n in range(1, len(t)+1) for s in combinations(t, n)},
               key=lambda f: (len(f), sorted(f)))
P = 41
MARK = {v: Q(p, P) for v, p in zip(
    FACES, (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37), strict=True)}
COLORS = [[v for v in FACES if len(v) == n] for n in (1, 2, 3)]


def in_color(t, s, color):
    return any(s == t*MARK[v] for v in color)


def allowed(i, j, a, b):
    if a == b == 0:
        return True
    return any(0 <= a <= MARK[v] and a*MARK[w] == b*MARK[v]
               for v, w in product(COLORS[i], COLORS[j]) if v < w)


def copy_candidates(t, s, u, color, scale=Q(1, 2*P)):
    # Enumerate every possible ray of the mixed test. Each forces one w.
    return {w for v in color
            if 0 <= (w := (MARK[v]*(t+scale*u)-s)/scale) <= u}


class LooseDimension(unittest.TestCase):
    def test_all_simplices_and_false_pairs(self):
        valid = rejected = 0
        for vertices in product(*COLORS):
            for m, n in product(range(5), repeat=2):
                if m+n > 4:
                    continue
                t = (Q(m, 4), Q(n, 4), Q(4-m-n, 4))
                s = tuple(a*MARK[v] for a, v in zip(t, vertices))
                expected = all(vertices[i] < vertices[j]
                               for i, j in combinations(range(3), 2) if t[i]*t[j])
                flat = curved = True
                for i, j in combinations(range(3), 2):
                    u = min(t[i], t[j])
                    a, b = [copy_candidates(t[h], s[h], u, COLORS[h]) for h in (i, j)]
                    self.assertEqual(a, {u*MARK[vertices[i]]})
                    self.assertEqual(b, {u*MARK[vertices[j]]})
                    flat &= allowed(i, j, a.pop(), b.pop())
                    curved &= allowed(i, j, s[i]*t[j], t[i]*s[j])
                self.assertEqual((flat, curved), (expected, expected))
                valid += expected
                rejected += not expected
        self.assertGreater(min(valid, rejected), 0)

    def test_vanishing_and_wrong_labels(self):
        for c in COLORS:
            self.assertTrue(in_color(0, 0, c))
            self.assertFalse(in_color(0, Q(1, P), c))
            for v in c:
                for u in (Q(0), Q(1, 10**30), Q(1)):
                    self.assertEqual(copy_candidates(1, MARK[v], u, c), {MARK[v]*u})
        # A large mixing weight already loses uniqueness for the first color.
        self.assertGreater(len(copy_candidates(1, MARK[COLORS[0][0]], 1, COLORS[0], Q(1))), 1)

    def test_mover_counts(self):
        for k in range(1, 9):
            pairs = list(combinations(range(k), 2))
            common = 2*k + k + 1 + 2*(k-1)
            flat = common + len(pairs)*sum((2, 2, 2, 8, 2, 1))
            curved = common + len(pairs)*(2*2+1)
            self.assertEqual(flat, 5*k-1+17*k*(k-1)//2)
            self.assertEqual(curved, 5*k-1+5*k*(k-1)//2)
            if k == 3:
                self.assertEqual((flat, curved), (65, 29))


if __name__ == '__main__':
    unittest.main()
