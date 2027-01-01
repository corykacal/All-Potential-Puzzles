"""Exact rational checks of the paid slider. No time-of-first-hit rule.

The spine has five readings. A cone on two points is attached to edge
0--1 and a cone on a hollow triangle to edge 2--3. At quarter resolution
the whole exit complex has just 47 labels.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import unittest


HEIGHT = (0, 1, 2, 3, 4, 1, 3, 3)  # in quarter turns
FACETS = ((0, 1), (0, 5), (1, 2), (3, 4), (2, 3, 6), (2, 6, 7), (2, 3, 7))
HALF = Q(1, 2)


def reading(u):
    return sum(x * h for x, h in zip(u, HEIGHT)) / 4


def label(*indices):
    return tuple(Q(indices.count(i), len(indices)) for i in range(len(HEIGHT)))


def labels():
    return {label(*c) for facet in FACETS for c in combinations_with_replacement(facet, 4)}


def sample(q, u):
    w = 2 * min(q, 1-q)
    p = min(1, 2*(1-q))
    h = p * reading(u)
    return (q, h, p-h) + tuple(w*x for x in u)


def distance(a, b):
    return sum(abs(x-y) for x, y in zip(a, b))


def travel(theta, samples):
    station = (0, theta, 1-theta) + (0,)*len(HEIGHT)
    tape = [station] + samples
    return 1 + sum(distance(a, b) for a, b in zip(tape, tape[1:]))


def extract(samples, base):
    """All knots include midpoint crossings. Each score is PL between knots."""
    def score(row, v):
        q, _, _, *z = row
        mass = z[v]
        if v == base[0]:
            mass += sum(x for x, h in zip(z, HEIGHT) if h > HEIGHT[v])
        return mass + abs(1-2*q)
    scores = [min(score(row, v) for row in samples) for v in base]
    total = sum(scores)
    return tuple(x/total for x in scores) if total else None


class PaidSlider(unittest.TestCase):
    def test_sampled_optimum(self):
        grid = labels()
        self.assertEqual(len(grid), 47)
        early = [sample(Q(1, 4), v) for v in grid]
        late = [sample(Q(3, 4), v) for v in grid]
        end = sample(1, label(0))
        for i, expected in enumerate([1, 2, 1, 12, 1]):
            theta = Q(i, 4)
            best = {}
            for u in grid:
                mid = sample(HALF, u)
                # Lower bound even allowing arbitrary changes between samples.
                lhs = min(travel(theta, [a, mid]) for a in early)
                rhs = min(distance(mid, b) + distance(b, end) for b in late)
                # Attainment with a slide followed by a constant label.
                witness = [sample(q, u) for q in (0, HALF, 1)]
                self.assertEqual(lhs+rhs, travel(theta, witness))
                self.assertEqual(lhs+rhs, 5 + 2*abs(theta-reading(u)))
                best[u] = lhs+rhs
            self.assertEqual(min(best.values()), 5)
            self.assertEqual(sum(cost == 5 for cost in best.values()), expected)

    def test_appearance_and_collapse(self):
        for base, apex in [((1, 5), 0), ((3, 6, 7), 2)]:
            theta = Q(3, 4)
            lo, hi = Q(HEIGHT[apex], 4), Q(HEIGHT[base[0]], 4)
            for u in labels():
                path = [sample(q, u) for q in (0, HALF, 1)]
                allowance = (travel(theta, path) - 5)/2
                if theta-hi <= allowance < theta-lo:
                    v = extract(path, base)
                    self.assertIsNotNone(v)
                    self.assertTrue(any(x == 0 for x in v))  # a proper face
                    if reading(u) == hi:
                        self.assertEqual(v, tuple(u[i] for i in base))
            tip = [sample(q, label(apex)) for q in (0, HALF, 1)]
            self.assertEqual(travel(theta, tip), 5 + 2*(theta-lo))
            self.assertIsNone(extract(tip, base))

    def test_nonmonotone_passages(self):
        base = (3, 6, 7)
        for pivot in base:
            a, b = sorted(set(base) - {pivot})
            for m in range(1, 6):
                u = label(*([pivot]*(32-m) + [a]*m))
                v = label(*([pivot]*(32-m) + [b]*m))
                for sign in (-1, 1):
                    # Change face at an actual vertex while reversing through
                    # the paid midpoint. h and k follow the same affine arm.
                    dip = HALF + sign*Q(m, 64)
                    path = [sample(0, u), sample(HALF, u), sample(dip, label(pivot)),
                            sample(HALF, v), sample(1, v)]
                    cost = travel(Q(3, 4), path)
                    # Reversing on the far side also lowers and restores
                    # the station coordinates, adding two more m/32 strokes.
                    self.assertEqual(cost, 5 + (4+sign)*Q(m, 32))
                    self.assertEqual(cost < Q(11, 2), sign < 0 or m <= 3)
                    self.assertNotEqual(u, v)
                    self.assertEqual(extract(path, base), tuple(int(pivot == x) for x in base))


if __name__ == '__main__':
    unittest.main()
