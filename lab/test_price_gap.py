"""Exact checks for research/travel/price_gap.md. No logarithmic floating point tests."""
from fractions import Fraction as F
from itertools import pairwise, product
import unittest

if __package__:
    from .route_rates import Gate, cyclic, reduced
else:
    from route_rates import Gate, cyclic, reduced


A, B, C = 1, 2, 3
RANGES = {A: (1, 6), B: (F(1, 2), 6), C: (1, 12)}
REF = {(A, B): 1176, (A, C): 396, (B, C): 876}


def pose_p(c, t, reward=0):
    m = 400
    if c == A:
        return (0, 0, 0, 0, 0, 0, t, 548 + reward // 2, 0, 0)
    if c == B:
        return (t, m-t, t, t, 0, m, 0, 0, 1228, 0)
    return (t, m-t, 0, m, m-t, m-t, m, 0, 0, 448)


def pose_q(c, z):
    if c == A:
        return (4*z, 4*z, 0, 0, 24-4*z, 0, 252, 0, 72)
    if c == B:
        return (4*z, 0, 20*z, 120*z, 0, 828-138*z, 42*z, 0, 0)
    return (0, 4*z, 10*z, 10*z, 0, 0, 0, 48-4*z, 6*z)


def gate(pose, ranges):
    slots = [[pose(c, t) for t in ranges[c]] for c in (A, B, C)]
    return Gate(slots, [(1,) * len(slots[0][0])], [1])


def distance(a, b):
    return sum(abs(x-y) for x, y in zip(a, b))


def stats(w):
    n = len(w)
    cuts = [i for i, c in enumerate(w) if c == A]
    h = sum(w[i-1] == w[(i+1) % n] for i in cuts)
    ends = [(w[(i+1) % n], w[j-1]) for i, j in zip(cuts, cuts[1:] + cuts[:1])]
    return len(cuts), h, ends.count((B, B)), ends.count((C, C))


def laps():
    seen = set()
    for n in range(2, 6):
        for w in reduced(3, n):
            if w[0] == w[-1] or w in seen:
                continue
            for i in range(n):
                v = w[i:] + w[:i]
                seen.update((v, v[::-1]))
            yield w


def stream(a, count):
    route = [(A, a)]
    for _ in range(count):
        route.extend([(B, a), (C, 2*a)])
        if a >= 3:
            route.extend([(B, a/6), (C, a/3)])
        a = route[-1][1]
        route.append((A, a))
    return route


def travel_q(route):
    return sum(distance(pose_q(i, x), pose_q(j, y))
               for (i, x), (j, y) in pairwise(route))


class PriceGapTests(unittest.TestCase):
    def test_edge_formulas(self):
        for (i, j), ref in REF.items():
            for r, z, v in product((0, 2), (0, 113, 400), (0, 275, 400)):
                p = distance(pose_p(i, z, r), pose_p(j, v, r))
                variable = {(A, B): 2*v+z, (A, C): 1200-2*v-z,
                            (B, C): 2*abs(z-v)}
                base = 1400 + r//2 if i == A else 2000
                self.assertEqual(p-ref, base+variable[i, j])
            for z, v in product((*RANGES[i], 1, 3), (*RANGES[j], 2, 6)):
                q = distance(pose_q(i, z), pose_q(j, v))-ref
                if (i, j) == (A, B):
                    self.assertEqual(q, -40*v + 4*abs(z-v))
                elif (i, j) == (A, C):
                    self.assertEqual(q, 10*v + 4*abs(z-v))
                else:
                    self.assertEqual(q, -92*z+6*v+10*abs(2*z-v)+10*abs(12*z-v))
                    self.assertGreaterEqual(q, 40*z-10*v+4*abs(2*z-v))
                    self.assertGreaterEqual(q, 10*v-40*z+4*abs(12*z-v))

    def test_laps(self):
        p = gate(pose_p, dict.fromkeys((A, B, C), (0, 400)))
        q = gate(pose_q, RANGES)
        for g in (p, q):
            for window in g.windows:
                for point in window:
                    self.assertTrue(all(z.denominator == 1 and z <= 1600 for z in point))
        for w in laps():
            n = len(w)
            k, h, bb, bc = stats(w)
            s = 877*n - 180*k + 780*(bb-bc)
            self.assertEqual(s, n+sum(REF[tuple(sorted(pair))]
                                      for pair in pairwise(w+w[:1])))
            np = cyclic(p, w)[0]*n
            nq = cyclic(q, w)[0]*n
            self.assertEqual(np, s+2000*n-800*(bb+bc)-400*h)
            self.assertGreaterEqual(nq, s-480*bb)
            self.assertGreater(np, nq)
            # Reward two changes just the private height of A by one.
            # 6 < 2^3 and 2^5 < 6^2 imply 5/19 < 1/L < 3/11.
            for r, t in product((0, 2), (F(-1, 100), 0, F(1, 100))):
                a = r-180*t
                lower = 2000+877*t+a*(F(5, 19) if a >= 0 else F(3, 11))
                self.assertLess(np+r*k-nq+t*nq, n*lower)

    def test_stream(self):
        route = stream(F(1), 500)
        self.assertEqual("".join(" ABC"[c] for c, _ in route[:12]), "ABCABCABCBCA")
        k = 0
        for n, (c, x) in enumerate(route):
            self.assertTrue(RANGES[c][0] <= x <= RANGES[c][1])
            if c == A and n:
                k += 1
                r, rem = divmod(n-3*k, 2)
                self.assertEqual(rem, 0)
                self.assertEqual(x, F(2**k, 6**r))
        self.assertEqual(travel_q(route), 876*(len(route)-1)-180*k)

    def test_periodic_approximants(self):
        for k in range(1, 35):
            # Round k log_6(2) to the nearest integer by comparing powers.
            r = next(j for j in range(k+1) if 2**(2*k) < 6**(2*j+1))
            a = F(1 if 2**k > 6**r else 6)
            route = stream(a, k)
            end = route[-1][1]
            n = 3*k+2*r
            self.assertEqual(len(route), n+1)
            self.assertEqual(end, a*F(2**k, 6**r))
            route[-1] = route[0]
            self.assertEqual(stats(tuple(c for c, _ in route[:-1])), (k, 0, 0, 0))
            self.assertEqual(travel_q(route), 876*n-180*k+4*abs(end-a))


if __name__ == "__main__":
    unittest.main()
