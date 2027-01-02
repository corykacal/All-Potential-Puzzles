"""Exact periodic rates for the three tetrahedra in research/travel/rate_corners.md."""
from fractions import Fraction as F
from itertools import permutations
import unittest

if __package__:
    from .route_rates import Gate, cyclic, reduced
else:
    from route_rates import Gate, cyclic, reduced


def pair():
    def tag(i, c):
        base = tuple(c * int(j == i) for j in range(3))
        return [base] + [tuple(x + 2*(j == i) + (j == k) for j, x in enumerate(base))
                         for k in range(3)]

    def gate(*slots):
        return Gate(slots, [(1, 1, 1)], [1])

    return (gate(tag(0, 1), tag(1, 1), tag(2, 2)),
            gate([(5, 5, 1), (3, 5, 1), (3, 4, 1), (5, 5, 0)],
                 [(5, 5, 3), (5, 3, 3), (4, 3, 3), (5, 5, 4)],
                 [(1, 1, 2), (0, 1, 2), (1, 0, 2), (0, 0, 3)]))


def discount(n):
    return F(6 if n % 2 else 4, 2**((n-1)//2))


def mean(n):
    return 3 + F(2, n+1), 3 + (14-discount(n))/(n+1)


def predict(lap):
    if 3 not in lap:
        return 3, 3
    cuts = [i for i, c in enumerate(lap) if c == 3]
    runs = [j-i-1 for i, j in zip(cuts, cuts[1:] + [cuts[0]+len(lap)])]
    return tuple(sum((n+1)*mean(n)[j] for n in runs)/len(lap) for j in (0, 1))


class CornerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gates = pair()

    def test_volumes(self):
        for gate in self.gates:
            for a, *vertices in gate.windows:
                rows = [[x-y for x, y in zip(v, a)] for v in vertices]
                det = sum((1 if (j-i) % 3 == 1 else -1)
                          * rows[0][i] * rows[1][j] * rows[2][k]
                          for i, j, k in permutations(range(3)))
                self.assertNotEqual(det, 0)

    def test_laps(self):
        seen = set()
        for size in range(2, 6):
            for w in reduced(3, size):
                if w[-1] == w[0] or w in seen:
                    continue
                for i in range(size):
                    rot = w[i:] + w[:i]
                    seen.update((rot, rot[::-1]))
                self.assertEqual(tuple(cyclic(g, w)[0] for g in self.gates), predict(w))
        for n in [5, 6, 7, 8]:
            lap = (3,) + tuple(1+i % 2 for i in range(n))
            self.assertEqual(tuple(cyclic(g, lap)[0] for g in self.gates), mean(n))

    def test_prices(self):
        for j in range(2, 62, 2):
            s = (discount(j-1)-discount(j+1))/2
            c = (14 - discount(j) - s*(j+1))/2
            value = 3 - c*3 + s
            for n in range(1, 128):
                p, q = mean(n)
                self.assertLessEqual(q-c*p, value)
                self.assertEqual(q-c*p == value, j == n)


if __name__ == "__main__":
    unittest.main()
