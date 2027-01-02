"""Exact checks for research/travel/two_sliders.md. Runs in about a minute."""
from fractions import Fraction as F
from itertools import product
from random import Random
import unittest

if __package__:
    from .route_rates import Gate, cyclic
else:
    from route_rates import Gate, cyclic

NAMES = "ABCDFG"
FORWARD = ("AB", "BC", "CD", "DA", "BF", "FG", "GA")
STEP = {"AB": 200, "BC": 200, "CD": 200, "DA": 200, "BF": 300, "FG": 200, "GA": 300}
SHIFT = 60, 30  # both devices get nonnegative coordinates
# Cheaper device: corner, direction of the reading, outward direction, range.
SHAPE = {
    "A": ((0, 0), (2, -2), (-1, -1), (1, 6)),
    "B": ((0, 100), (2, 2), (-1, 1), (1, 6)),
    "C": ((100, 100), (-3, 2), (1, 1), (1, 3)),
    "D": ((100, 0), (-3, -4), (1, -1), (1, 3)),
    "F": ((200, 100), (F(-4, 3), 2), (1, 1), (3, 6)),
    "G": ((200, 0), (F(-4, 3), F(-2, 3)), (1, -1), (3, 6)),
}
POT = {"A": -2, "B": 2, "C": -3, "D": 3, "F": F(-4, 3), "G": F(4, 3)}
# Supporting vector, coordinate that is matched, expected reading after the step.
SUPPORT = {
    "AB": ((0, 1), 0, 1), "BC": ((1, 0), 1, 1), "CD": ((F(1, 3), -1), 0, 1),
    "DA": ((-1, 0), 1, 2), "BF": ((1, 0), 1, 1), "FG": ((F(-1, 2), -1), 0, 1),
    "GA": ((-1, 0), 1, F(1, 3)),
}


def dear(r):
    return {"A": [(80, 0), (120, 0), (100, -1)], "B": [(200, 80), (200, 120), (201, 100)],
            "C": [(80, 200), (120, 200), (100, 201)], "D": [(0, 80), (0, 120), (-1, 100)],
            "F": [(30, 250), (70, 250), (50, 251)],
            "G": [(-50-r, 130), (-50-r, 170), (-51-r, 150)]}


def seat(c, x, w=0):
    o, v, d, _ = SHAPE[c]
    return tuple(o[i]+x*v[i]+w*d[i] for i in (0, 1))


def cheap():
    return {c: [seat(c, s[3][0]), seat(c, s[3][1]), seat(c, s[3][0], 1)]
            for c, s in SHAPE.items()}


def gate(hulls, shift):
    return Gate([[tuple(v+shift for v in p) for p in hulls[c]] for c in NAMES], [(1, 1)], [1])


def dist(p, q):
    return sum(abs(a-b) for a, b in zip(p, q))


def mean(g, w):
    return cyclic(g, [NAMES.index(c)+1 for c in w])[0]


def laps(n):
    for w in product(NAMES, repeat=n):
        turns = [w[i:]+w[:i] for i in range(n)]
        if all(a != b for a, b in zip(w, w[1:]+w[:1])) and w == min(turns+[t[::-1] for t in turns]):
            yield "".join(w)


class TwoSliders(unittest.TestCase):
    def test_triangles(self):
        self.assertEqual(cheap(), {
            "A": [(2, -2), (12, -12), (1, -3)], "B": [(2, 102), (12, 112), (1, 103)],
            "C": [(97, 102), (91, 106), (98, 103)], "D": [(97, -4), (91, -12), (98, -5)],
            "F": [(196, 106), (192, 112), (197, 107)], "G": [(196, -2), (192, -4), (197, -3)]})
        for hulls in (dear(0), dear(1), cheap()):
            gate(hulls, SHIFT[0])  # raises an error if two openings meet
            for a, b, c in hulls.values():
                self.assertNotEqual((b[0]-a[0])*(c[1]-a[1]), (b[1]-a[1])*(c[0]-a[0]))

    def test_supporting_vectors(self):
        for e, (p, i, f) in SUPPORT.items():
            x, y = e
            for sign in (1, -1):
                v = list(p)
                v[i] += sign*(1-abs(F(p[i])))
                self.assertLessEqual(max(map(abs, v)), 1)
                for (a, s), (b, t) in product(product((0, 1), repeat=2), repeat=2):
                    if a and s or b and t:
                        continue
                    r0, r1 = SHAPE[x][3][a], SHAPE[y][3][b]
                    p0, p1 = seat(x, r0, s), seat(y, r1, t)
                    value = sum(c*(m-n) for c, n, m in zip(v, p0, p1))
                    miss = 1 if e != "FG" else F(1, 3)
                    gap = (seat(y, r1)[i]-seat(x, r0)[i])*(1-abs(F(p[i])))
                    self.assertEqual(abs(gap), 2*miss*abs(r1-f*r0))
                    self.assertGreaterEqual(
                        value, STEP[e]-100+POT[y]*r1-POT[x]*r0+sign*gap)

    def test_other_pairs(self):
        for r in (0, 1):
            mid = {c: tuple(F(a+b, 2) for a, b in zip(h[0], h[1])) for c, h in dear(r).items()}
            q = cheap()
            for a, b in product(NAMES, repeat=2):
                if a != b and a+b not in FORWARD and b+a not in FORWARD:
                    low = dist(SHAPE[a][0], SHAPE[b][0])-48
                    self.assertLessEqual(dist(mid[a], mid[b]), low+48+r)
                    for u, v in product(q[a], q[b]):
                        self.assertGreaterEqual(dist(u, v), low)

    def test_all_short_laps(self):
        # log 2 / log 6 > 5/13 since 2^8 > 3^5 gives 2^13 > 6^5.
        p, p1, q = gate(dear(0), 60), gate(dear(1), 60), gate(cheap(), 30)
        for n in range(2, 5):
            for w in laps(n):
                m = mean(q, w)
                self.assertLess(mean(p, w)-m, 100)
                self.assertLess(mean(p1, w)-m, 100+F(5, 26))
                self.assertLess(m-mean(p, w), 88)

    def test_one_way_laps(self):
        p, q = gate(dear(1), 60), gate(cheap(), 30)
        for w, loops in (("ABCDABFG", (1, 1)), ("ABCDABCDABFG", (2, 1))):
            n = len(w)
            self.assertEqual(n*(mean(p, w)-1), 800*loops[0]+1002*loops[1])
            self.assertGreater(n*(mean(q, w)-1), 400*loops[0]+600*loops[1])

    def test_stream(self):
        x, bill, steps, count = F(1), 0, 0, 0
        for _ in range(400):
            small = x < 3
            y = 2*x if small else x/3
            word = "ABCD" if small else "ABFG"
            route = [seat(c, x) for c in word]+[seat("A", y)]
            for c in word:
                lo, hi = SHAPE[c][3]
                self.assertTrue(lo <= x <= hi)
            bill += sum(dist(a, b) for a, b in zip(route, route[1:]))
            steps += 400 if small else 600
            count += not small
            x = y
        self.assertEqual(bill, steps-2*(x-1))
        self.assertEqual(count, 154)  # 400 log 2 / log 6 = 154.7...

    def test_folding_one_slider(self):
        # With one slider on the dearer device some back-and-forth lap is best.
        rng = Random(4)
        for _ in range(3):
            cuts = sorted(rng.sample(range(40), 6))
            order = rng.sample(range(3), 3)
            p = Gate([[(cuts[2*i],), (cuts[2*i+1],)] for i in order], [(1,)], [1])
            q = Gate([[(20*i+rng.randrange(9), rng.randrange(30)) for _ in range(2)]
                      for i in range(3)], [(1, 1)], [1])
            gain = {n: max(cyclic(p, w)[0]-cyclic(q, w)[0]
                           for w in product((1, 2, 3), repeat=n)
                           if all(a != b for a, b in zip(w, w[1:]+w[:1])))
                    for n in (2, 3, 4, 5)}
            self.assertEqual(max(gain.values()), max(gain[2], gain[4]))


if __name__ == "__main__":
    unittest.main()
