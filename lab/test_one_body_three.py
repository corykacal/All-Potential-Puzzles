"""Exact checks for research/universal/one_body_three.md.  Rational arithmetic only."""
import os
import random
import sys
import unittest
from fractions import Fraction as F
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from one_body_three import blocked, build, caps, closure, lift, pose

BOX = {(1, 1, 1, 1)}
SPHERE3 = {c for c in closure(BOX) if c != (1, 1, 1, 1)}                       # boundary of a four-cube


def circle_times_sphere():
    """boundary of (square ring) x (two more intervals), a circle times a two-sphere"""
    solid = {(a, b, 1, 1) for a in (1, 3, 5) for b in (1, 3, 5) if (a, b) != (3, 3)}
    count = {}
    for c in solid:
        for i in range(4):
            for e in (1, -1):
                f = c[:i] + (c[i] + e,) + c[i + 1:]
                count[f] = count.get(f, 0) + 1
    return closure({f for f, k in count.items() if k == 1})


BAND = ((1, 1, 0), (3, 1, 0), (3, 3, 0), (2, 3, 1), (1, 3, 2), (1, 1, 2), (0, 1, 1))   # seven squares, one side only


def homology(cells, p):
    """Betti numbers over the field with p elements from the cubical boundary"""
    by = {}
    for c in cells:
        by.setdefault(sum(x % 2 for x in c), []).append(c)
    top, rank = max(by), {}
    for k in range(1, top + 1):
        index = {c: i for i, c in enumerate(sorted(by[k - 1]))}
        pivots = {}
        r = 0
        for c in by[k]:
            row, sign = {}, 1
            for i, x in enumerate(c):
                if x % 2:
                    for e in (1, -1):
                        row[index[c[:i] + (x + e,) + c[i + 1:]]] = sign * e % p
                    sign = -sign
            while row:
                j = min(row)
                if j not in pivots:
                    inv = pow(row[j], -1, p)
                    pivots[j] = {i: v * inv % p for i, v in row.items()}
                    r += 1
                    break
                f = row[j]
                for i, v in pivots[j].items():
                    z = (row.get(i, 0) - f * v) % p
                    if z:
                        row[i] = z
                    else:
                        row.pop(i, None)
        rank[k] = r
    return [len(by.get(k, ())) - rank.get(k, 0) - rank.get(k + 1, 0) for k in range(top + 1)]


def plane_set():
    """the band at level 0, its rim at all levels, a full box at the other level: a projective plane"""
    band = closure(BAND)
    use = {e: sum(e in closure({s}) for s in BAND) for e in band if sum(x % 2 for x in e) == 1}
    rim = closure({e for e, k in use.items() if k == 1})
    lid = {(a, b, 1, 2) for a in (1, 3) for b in (1, 3)}
    return {c + (0,) for c in band} | {c + (x,) for c in rim for x in (0, 1, 2)} | closure(lid)


def carrier(z):
    """the open lattice cell containing a point"""
    out = []
    for x in z:
        k = 2 * (x // 2)
        out.append(int(k) if x == k else int(k) + 1)
    return tuple(out)


class OneBodyThree(unittest.TestCase):
    def test_caps_of_the_convex_surface(self):
        """every cap is negative at its own barycentre and nonnegative at every other vertex of the surface"""
        for t in product(range(-4, 5), repeat=2):
            seen = set()
            for a, b, c in caps(t):
                for u, v in product(range(t[0] - 5, t[0] + 6), range(t[1] - 5, t[1] + 6)):
                    h = lift((u, v)) - (a * u + b * v + c)
                    self.assertTrue(h < 0 if (u, v) == t else h >= 0)
                    if h == 0:
                        seen.add((u - t[0], v - t[1]))
            around = {(0, 0): set(), (1, 0): {(1, 0), (-1, 0), (0, 1), (0, -1)}}.get(
                (t[0] % 2, t[1] % 2), {(1, 0), (-1, 0), (0, 1), (0, -1)})
            if t[0] % 2 and t[1] % 2:
                around = set(product((-1, 0, 1), repeat=2)) - {(0, 0)}
            self.assertEqual(seen, around)

    def test_lift_is_linear_on_barycentric_triangles(self):
        rng = random.Random(1)
        for _ in range(300):
            c = (2 * rng.randint(-3, 3) + 1, 2 * rng.randint(-3, 3) + 1)
            e, f = rng.choice((1, -1)), rng.choice((1, -1))
            m, k = (c[0] + e, c[1]), (c[0] + e, c[1] + f)
            if rng.random() < .5:
                m = (c[0], c[1] + f)
            w = [rng.randint(0, 5) for _ in range(3)]
            w[0] += 1
            pts = (c, m, k)
            y = tuple(F(sum(a * p[i] for a, p in zip(w, pts)), sum(w)) for i in (0, 1))
            self.assertEqual(lift(y), F(sum(a * lift(p) for a, p in zip(w, pts)), sum(w)))

    def test_free_poses_are_the_given_set(self):
        rng = random.Random(5)
        for cells, count in ((SPHERE3, 700), (circle_times_sphere(), 260), (plane_set(), 400)):
            fields, L = build(cells)
            for f in fields:
                self.assertTrue(any(f.escape))
                self.assertTrue(all(sum(x * y for x, y in zip(a, f.escape)) >= 0 for a, _ in f.ineqs))
            hi = [max(c[i] for c in cells) for i in range(4)]
            good, inside = sorted(cells), 0
            for n in range(count):
                if n % 2:
                    c = rng.choice(good)
                    z = [F(x) + (F(rng.randint(-7, 7), 8) if x % 2 else 0) for x in c]
                else:
                    z = [F(rng.randint(-1, 8 * h + 1), 8) if rng.random() < .6 else F(rng.randint(0, h)) for h in hi]
                X, Y = tuple(z[:2]), tuple(z[2:])
                d, wz, bad = lift(Y), -L * X[1], False
                if rng.random() < .2:
                    d += F(rng.choice((-1, 1)), rng.randint(1, 50))
                    bad = True
                elif rng.random() < .1:
                    wz += F(rng.choice((-1, 1)), 1000)
                    bad = True
                legal = not bad and carrier(z) in cells
                self.assertEqual(not any(blocked(f, pose(X, Y, d, wz)) for f in fields), legal, (z, d, wz))
                inside += legal
            self.assertGreater(inside, count // 5)

    def test_shapes(self):
        self.assertEqual(homology(SPHERE3, 2), [1, 0, 0, 1])
        self.assertEqual(homology(circle_times_sphere(), 3), [1, 1, 1, 1])
        self.assertEqual((homology(closure(BAND), 2), homology(closure(BAND), 3)), ([1, 1, 0], [1, 1, 0]))
        out = plane_set()
        self.assertEqual((homology(out, 2), homology(out, 3)), ([1, 1, 1, 0], [1, 0, 0, 0]))
        print("fields", [len(build(c)[0]) for c in (SPHERE3, circle_times_sphere(), out)], "cells",
              [len(c) for c in (SPHERE3, circle_times_sphere(), out)])

    def test_screw_trap(self):
        """on the space of right-handed screws q = w every station reads an invertible linear map"""
        rng = random.Random(2)
        for _ in range(500):
            s = [F(rng.randint(-99, 99), rng.randint(1, 9)) for _ in range(3)]
            M = [[1, s[2], -s[1]], [-s[2], 1, s[0]], [s[1], -s[0], 1]]          # w -> w + w x s
            D = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                 + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
            self.assertEqual(D, 1 + sum(x * x for x in s))


if __name__ == "__main__":
    unittest.main()
