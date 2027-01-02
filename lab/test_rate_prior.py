"""Checks for the four openings in research/travel/rate_prior.md."""

from fractions import Fraction as F
from itertools import pairwise, product
import sys
import unittest

if __package__:
    from .convex_words import Gate
else:
    from convex_words import Gate


LABELS = "XYTU"
PHASE = dict(zip(LABELS, (0, 0, 1, 2)))
INTERVAL = {"X": (1, 3), "Y": (3, 6), "T": (1, 6), "U": (1, 6)}


def output(c, x):
    return {"X": 2 * x, "Y": F(x, 3), "T": x, "U": x}[c]


def pose(device, c, t, extra=True):
    p = PHASE[c]
    if device == "P":
        main = [0] * 3
        main[p - 1], main[p] = 20, t
    else:
        assert INTERVAL[c][0] <= t <= INTERVAL[c][1]
        s = output(c, t)
        pairs = [(0, 0)] * 3
        pairs[p - 1], pairs[p] = (t, 6 - t), (s, 6 - s)
        main = [x for pair in pairs for x in pair]
    private = [0] * 4
    private[LABELS.index(c)] = 2 if device == "P" and c == "Y" and extra else 1
    return tuple(main + private)


def gate(device, extra=True):
    windows = [[pose(device, c, t, extra)
                for t in ((0, 20) if device == "P" else INTERVAL[c])] for c in LABELS]
    return Gate(windows, [(1,) * len(windows[0][0])], [1])


def distance(a, b):
    return sum(abs(x - y) for x, y in zip(a, b))


def bill(route):
    origin = (0,) * len(route[0])
    return len(route) + 2 + sum(distance(x, y) for x, y in pairwise([origin, *route, origin]))


def stream(n):
    x = F(1)
    for i in range(n):
        c = ("X" if x < 3 else "Y", "T", "U")[i % 3]
        yield c, x
        x = output(c, x)


class RateExample(unittest.TestCase):
    def test_stream(self):
        for n in (1, 3, 5, 9, 31, 101, 1001):
            route = list(stream(n))
            word = "".join(c for c, _ in route)
            m, y = (n + 2) // 3, word.count("Y")
            self.assertLessEqual(6**y, 2**m)
            self.assertLess(2**m, 6**(y+1))
            q = bill([pose("Q", c, x) for c, x in route])
            for extra in (True, False):
                p = bill([pose("P", c, 0, extra) for c in word])
                self.assertEqual(p - q, 28*n - 12 + 2*extra*y)
                if n == 9 and extra:
                    self.assertEqual(p - q, 242)

    def test_turns(self):
        # Every phase pattern has a reduced lift by alternating X,Y on zero runs.
        for phases in product(range(3), repeat=7):
            steps = [(b - a) % 3 for a, b in pairwise(phases)]
            centers = {i for i in range(1, len(steps)) if steps[i-1:i+1] == [2, 1]}
            route = [pose("P", "XTU"[p], 20 if i in centers else 0)[:3]
                     for i, p in enumerate(phases)]
            self.assertEqual(bill(route) - 9, 40 * (7 - steps.count(0) - len(centers)))
            cuts = sum(a and b and a != b for a, b in pairwise(steps)) + steps.count(0)
            self.assertLessEqual(cuts + 1, 2 * (steps.count(0) + len(centers) + 1))

    def test_one_integral_simplex(self):
        devices = list(product("PQ", LABELS))
        B = 512
        vertices = []
        for i, (device, c) in enumerate(devices):
            lo, hi = (0, 20) if device == "P" else INTERVAL[c]
            for t in (lo, hi):
                main = list(pose(device, c, t)[:-4])
                row = main + [0] * (6 - len(main)) + [B] * 8 + [0] * 8
                row[6 + i], row[14 + i] = 30 - 8*(device == "P") - (t - lo), t - lo
                vertices.append(row)
        avg = [F(a + b, 2) for a, b in zip(vertices[4], vertices[6])]
        for j in (*range(6), 13):
            vertices.append([x + (k == j) for k, x in enumerate(avg)])
        self.assertEqual(len(vertices), 23)
        self.assertTrue(all(len(v) == 22 for v in vertices))
        self.assertTrue(all(F(x).denominator == 1 and 0 <= x <= B + 1
                            for v in vertices for x in v))

        # Affine rank of the 23 actual vertices over the rationals.
        rows = [list(map(F, [1] + v)) for v in vertices]
        for j in range(23):
            pivot = next(k for k in range(j, 23) if rows[k][j])
            rows[j], rows[pivot] = rows[pivot], rows[j]
            for k in range(j + 1, 23):
                factor = rows[k][j] / rows[j][j]
                rows[k] = [x - factor*y for x, y in zip(rows[k], rows[j])]

        for device, extra in product("PQ", (False, True)):
            active, original = [], []
            for index, c in enumerate("XYTUXTU"):
                i = devices.index((device, c))
                slot = index % 2
                point = vertices[2*i + slot].copy()
                point[6 + i] += 2*B + 8*(device == "P") + int(extra and device == "P" and c == "Y")
                self.assertGreater(point[6 + i], 2 * B)
                self.assertLessEqual(max(point), 1600)
                active.append(point)
                t = ((0, 20) if device == "P" else INTERVAL[c])[slot]
                original.append(pose(device, c, t, extra))
            n = len(active)
            self.assertEqual(bill(active) - bill(original), 58*n + 2*B*(n+8))
        for extra, c in product((False, True), LABELS):
            p = min(2*(sum(v) + 2*B + 8 + (extra and c == "Y")) for v in vertices)
            q = min(2*(sum(v) + 2*B) for v in vertices)
            self.assertEqual(p-q, bill([pose("P", c, 0, extra)]) -
                             bill([pose("Q", c, INTERVAL[c][0])]))

    def test_exact_optimization(self):
        # Independent rational LP receives only the two endpoint lists.
        p, q = gate("P"), gate("Q")
        words = ["X", "Y", "XTU", "UTY", "TXT", "XYX", "XTUXT"]
        if "--full" in sys.argv:
            words.extend(["XTUXTUYTU", "XTUXTUXTUXT"])
        for word in words:
            labels = tuple(1 + LABELS.index(c) for c in word)
            delta = p.solve(labels)["costs"][0] - q.solve(labels)["costs"][0]
            n = len(word)
            upper = 28*n - 12 + 2*word.count("Y")
            if word in ("TXT", "XYX", "XTUXTUXTUXT"):
                self.assertLess(delta, upper)
            else:
                self.assertEqual(delta, upper)


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]])
