"""Exact checks for research/travel/rotation_carrier.md. Runs in under a minute."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .route_rates import Gate, cyclic
else:
    from route_rates import Gate, cyclic

NAMES = "ABCDE"
OPEN = {
    "A": [(F(-1, 10), F(1, 10)), (F(1, 10), F(-1, 10))],
    "B": [(F(-1, 10), F(-6, 5)), (F(1, 3), F(-1, 3)), (F(11, 10), F(1, 20))],
    "C": [(F(9, 10), F(107, 100)), (F(11, 10), F(93, 100))],
    "D": [(F(-11, 10), F(-3, 44)), (F(-35, 233), F(135, 233)), (F(1, 10), F(32, 25))],
    "E": [(F(-11, 10), F(-21, 22)), (F(-9, 10), F(-23, 22))],
}
LOOP = {1: "ABCD", 2: "ABED"}
CENTER = {1: [(0, 0), (1, 0), (1, 1), (0, 1)], 2: [(0, 0), (0, -1), (-1, -1), (-1, 0)]}
ETA = F(2, 5)


def prices(kind, s):
    """Price vectors of the four steps of a loop that starts at A with reading s."""
    if kind == 1:
        y = s - 1 - ETA
        z = 1 - (1 - y) / 2
        v = 1 - (1 + z) / F(7, 10)
        return [(1, y), (z, 1), (-1, v), (-1 + F(14, 5) * (1 + v), -1)], 2 * s
    z = 1 + ETA - s
    v = -1 + (1 + z) / 2
    t = -1 + F(5, 11) * (1 - v)
    return [(z, -1), (-1, v), (t, 1), (1, 1 - (1 - t) / F(15, 22))], s / 3


class RotationCarrier(unittest.TestCase):
    def test_matched_poses_lie_on_edges(self):
        edge = {(1, 1): (1, 2), (2, 1): (0, 1), (1, 3): (1, 2), (2, 3): (0, 1),
                (1, 0): (0, 1), (2, 0): (0, 1), (1, 2): (0, 1), (2, 2): (0, 1)}
        for (k, i), (a, b) in edge.items():
            c, h = CENTER[k][i], OPEN[LOOP[k][i]]
            u, v = h[a], h[b]
            t = (c[0] - u[0]) / (v[0] - u[0])
            self.assertTrue(0 < t < 1)
            self.assertEqual(c[1], u[1] + t * (v[1] - u[1]))

    def test_laps(self):
        g = Gate([[(x + 2, y + 2) for x, y in OPEN[c]] for c in NAMES], [(1, 1)], [1])
        for n in range(1, 4):
            for w in product((1, 2), repeat=n):
                word = [NAMES.index(c) + 1 for k in w for c in LOOP[k]]
                self.assertLess(cyclic(g, word)[0] - 1, 1)

    def test_long_lap(self):
        s, steps, count = ETA, [], [0, 0]
        for _ in range(300):
            kind = 1 if s < 3 * ETA else 2
            p, s = prices(kind, s)
            for c, (a, b), q in zip(LOOP[kind], CENTER[kind], p):
                self.assertTrue(max(map(abs, q)) <= 1)
                steps.append((c, (a, b), q))
            count[kind - 1] += 1
            self.assertTrue(ETA <= s <= 6 * ETA)
        low = 0
        for i, (c, m, q) in enumerate(steps):
            r = steps[i - 1][2]
            u = r[0] - q[0], r[1] - q[1]
            best = min(u[0] * x + u[1] * y for x, y in OPEN[c])
            if i:  # the matched pose is optimal at every visit but the closing one
                self.assertEqual(best, u[0] * m[0] + u[1] * m[1])
            low += best
        self.assertGreaterEqual(low, len(steps) - F(2, 5))
        self.assertEqual(count[1], 116)  # 300 log 2 / log 6 = 116.06...


if __name__ == "__main__":
    unittest.main()
