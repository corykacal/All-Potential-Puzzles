"""Exact support planes and independent circular LPs for price_handles.md."""
from fractions import Fraction as F
from itertools import pairwise, permutations, product
import unittest

if __package__:
    from .route_rates import Gate, cyclic
    from .test_price_gap import A, B, C, RANGES, distance, laps, stats, stream
else:
    from route_rates import Gate, cyclic
    from test_price_gap import A, B, C, RANGES, distance, laps, stats, stream


REF = {(A, B): 360, (A, C): 232, (B, C): 128}
PADDING = {
    "P": {A: (2, -1), B: (1, 3), C: (1, 2)},
    "Q": {A: (1, 3), B: (1, -3), C: (2, 1)},
}


def pose(device, i, x, reward=0):
    j = 1432 + reward//2
    if device == "P":
        p = {A: (0, x, 0), B: (j+x, 0, 2128), C: (j+x, 2800-x, 800-x)}[i]
    else:
        p = {A: (8*x, 48*x, 360-34*x), B: (16*x, 48*x, 12*x), C: (8*x, 4*x, 128-4*x)}[i]
    return tuple(8+v for v in p)


def gate(device, solid=True, reward=0):
    windows = []
    for i in (A, B, C):
        bounds = RANGES[i] if device == "Q" else (0, 800)
        window = [pose(device, i, x, reward) for x in bounds]
        if solid:
            reserve, axis = PADDING[device][i]
            for j in (1, 2, 3):
                if j != reserve:
                    v = list(window[0])
                    v[abs(axis)-1] += 8 if axis > 0 else -8
                    v[j-1] += 1
                    window.append(tuple(v))
        windows.append(window)
    return Gate(windows, [(1, 1, 1)], [1])


def certificates(z, x, y):
    # Each item gives the ordered difference second minus first, a supporting
    # vector and its exact affine form above reference for input pair (x,y).
    w = F(4+z, 8)
    yield A, B, (1, F(-32+z, 48), -1), -28*y-10*x+z*(y-x)
    yield A, C, (w, -1, -1), 4*y+10*x+z*(y-x)
    yield B, C, (w, -1, 1), 28*x-4*y+z*(y-2*x)
    yield B, C, (1, F(z, 4), 1), 4*y-28*x+z*(y-12*x)


def dot(v, a, b):
    return sum(t*(y-x) for t, x, y in zip(v, a, b))


class ThreeHandles(unittest.TestCase):
    def test_tetrahedra(self):
        for g in (gate("P"), gate("P", reward=2), gate("Q")):
            for window in g.windows:
                for pt in window:
                    self.assertTrue(all(0 <= u <= 5000 and u.denominator == 1 for u in pt))
                rows = [[y-x for x, y in zip(window[0], v)] for v in window[1:]]
                det = sum((1 if (j-i) % 3 == 1 else -1)*rows[0][i]*rows[1][j]*rows[2][k]
                          for i, j, k in permutations(range(3)))
                self.assertNotEqual(det, 0)

    def test_certificates(self):
        g = gate("Q")
        for z, x, y in product((-2, 2), (1, 6), (1, 6)):
            for i, j, v, value in certificates(z, x, y):
                self.assertLessEqual(max(map(abs, v)), 1)
                self.assertEqual(dot(v, pose("Q", i, x), pose("Q", j, y)), REF[i, j]+value)
                for c, sign in ((i, -1), (j, 1)):
                    a, _, b, d = g.windows[c-1]
                    for pt in (b, d):
                        self.assertGreaterEqual(sign*dot(v, a, pt), 1)

    def test_stream(self):
        route = stream(F(1), 500)
        bill = sum(distance(pose("Q", i, x), pose("Q", j, y))
                   for (i, x), (j, y) in pairwise(route))
        self.assertEqual(bill, 128*(len(route)-1)+336*500+10*(route[-1][1]-1))

    def test_commuting_branches(self):
        # Both exact paths from 3 to 2 exist in three dimensions.
        paths = [
            [(A, 3), (B, 3), (C, 6), (A, 6), (B, 6), (C, 12),
             (B, 1), (C, 2), (A, 2)],
            [(A, 3), (B, 3), (C, 6), (B, F(1, 2)), (C, 1), (A, 1),
             (B, 1), (C, 2), (A, 2)],
        ]
        for route in paths:
            bill = sum(distance(pose("Q", i, x), pose("Q", j, y))
                       for (i, x), (j, y) in pairwise(route))
            self.assertEqual(bill, 8*128+2*336-10)
        # Either way of sharing the two planar coordinates makes the two
        # bills differ, already with unit axis prices.
        for a1, a2 in ((1, 12), (2, 1)):
            def planar(i, t):
                u, v = {A: (a1, a2), B: (2, 12), C: (1, 1)}[i]
                return u*t, v*t

            bills = [sum(distance(planar(i, x), planar(j, y))
                         for (i, x), (j, y) in pairwise(route)) for route in paths]
            self.assertGreater(bills[0], bills[1])

    def test_closed_detour(self):
        # Closing a short and a long gap forces a mismatch. Independent
        # optimization here allows every pose, including the added vertices.
        w = (A, B, C, A, B, C, B, C)
        for solid in (False, True):
            self.assertEqual(cyclic(gate("Q", solid), w)[0]*8, 1706)
            for r in (0, 2):
                self.assertEqual(cyclic(gate("P", solid, r), w)[0]*8, 33704+2*r)

    def test_laps(self):
        for solid in (False, True):
            p, q = gate("P", solid), gate("Q", solid)
            for w in laps():
                k, h, bb, bc = stats(w)
                n = len(w)
                s = 129*n+336*k+128*(bb-bc)
                self.assertEqual(s, n+sum(REF[tuple(sorted(pair))]
                                          for pair in pairwise(w+w[:1])))
                np = cyclic(p, w)[0]*n
                nq = cyclic(q, w)[0]*n
                self.assertEqual(np, s+4000*n-800*(bb+bc+h))
                self.assertGreaterEqual(nq, s-506*(bb+bc)-50*h)
                self.assertGreater(np, nq)
                # R=2 raises every A edge in P by one.
                # 6 < 2^3 and 2^5 < 6^2 give 5/19 < 1/L < 3/11.
                for r, t in product((0, 2), (F(-1, 1000), 0, F(1, 1000))):
                    a = r+336*t
                    lower = 4000+129*t+a*(F(5, 19) if a >= 0 else F(3, 11))
                    self.assertLess(np+r*k-nq+t*nq, n*lower)


if __name__ == "__main__":
    unittest.main()
