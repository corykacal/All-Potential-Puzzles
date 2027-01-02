"""Exact checks of the contact list in one_body_solid.py.  Everything about the free set is read off from the contacts."""
import random
import unittest
from fractions import Fraction as F
from itertools import product

from one_body_solid import blocked, box, build, closure, coil, pose, thicken


def linear(fields):
    """each contact as integer inequalities in (Y1, Y2, d, g1, g2, g3): k.v + c > 0"""
    units = [[0] * 6] + [[int(i == j) for j in range(6)] for i in range(6)]
    out = []
    for f in fields:
        forms = []
        for a, c in f.ineqs:
            values = []
            for u in units:
                q, w = pose(u[:2], u[2], u[3:])
                s = f.station
                o = (q[0] + w[1] * s[2] - w[2] * s[1], q[1] + w[2] * s[0] - w[0] * s[2], q[2] + w[0] * s[1] - w[1] * s[0])
                values.append(sum(F(x) * y for x, y in zip(a, o)) - c)
            row = [v - values[0] for v in values[1:]] + [values[0]]
            row = [16 * x for x in row]
            assert all(x.denominator == 1 for x in row)
            forms.append([int(x) for x in row])
        out.append(forms)
    return out


def free(forms, Y, d, g):
    """exact test of one pose against all contacts; coordinates may be fractions"""
    v = (*Y, d, *g)
    return not any(all(sum(k * x for k, x in zip(row, v)) + row[6] > 0 for row in f) for f in forms)


def homology(cells, boundary, p):
    """Betti numbers over GF(p) of a cell complex given by dimensions and signed boundaries"""
    top = max(cells.values())
    layers = [[c for c in cells if cells[c] == d] for d in range(top + 1)]
    rank, skip = [0] * (top + 2), set()
    for d in range(top, 0, -1):
        pivots = {}
        for c in layers[d]:
            if c in skip:
                continue
            col = {}
            for s, f in boundary(c):
                col[f] = (col.get(f, 0) + s) % p
            col = {f: s for f, s in col.items() if s}
            while col and max(col) in pivots:
                m = max(col)
                other = pivots[m]
                k = -col[m] * pow(other[m], p - 2, p)
                for f, s in other.items():
                    t = (col.get(f, 0) + k * s) % p
                    if t:
                        col[f] = t
                    else:
                        col.pop(f, None)
            if col:
                pivots[max(col)] = col
        rank[d], skip = len(pivots), set(pivots)
    return [len(layers[d]) - rank[d] - rank[d + 1] for d in range(top + 1)]


def grid_boundary(c):
    sign = 1
    for i, x in enumerate(c):
        if x % 2:
            yield sign, c[:i] + (x + 1,) + c[i + 1:]
            yield -sign, c[:i] + (x - 1,) + c[i + 1:]
            sign = -sign


# The square of Y as a disc with two corner points P, Q, the two arcs BOTTOM and REST between them, and the inside DISC.
SQUARE = {0: (0, ()), 1: (0, ()), 2: (1, ((1, 1), (-1, 0))), 3: (1, ((1, 1), (-1, 0))), 4: (2, ((1, 2), (-1, 3)))}
CORNERS, BOTTOM, REST, INSIDE = ((-1, F(-1, 2)), (1, F(-1, 2))), (F(1, 3), -1), (0, 1), (0, 0)


def height(Y):
    return max(abs(Y[0]), abs(Y[1]))


class Solid(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {}
        for name, n, tunnel in (("plane", 2, (1, 1)), ("three", 3, (1, 1)), ("apart", 1, (-1, 1))):
            cubes = thicken(coil(n))
            cls.cases[name] = (cubes, build(cubes, tunnel), tunnel)

    def spaces(self, name):
        """read the free cells of W over each part of the square off from the contacts"""
        cubes, fields, tunnel = self.cases[name]
        forms, (lo, hi) = linear(fields), box(cubes)
        grid = list(product(*[range(2 * lo[i], 2 * hi[i] + 1) for i in range(3)]))
        over = {}
        for part, Ys in (("inside", [INSIDE]), ("bottom", [BOTTOM]), ("rest", [REST, *CORNERS])):
            near = [f for f in forms if all(sum(k * x for k, x in zip(r[:3], (*Ys[0], height(Ys[0])))) + r[6]
                    + sum(max(k * 2 * lo[i] / 2, k * 2 * hi[i] / 2) for i, k in enumerate(r[3:6])) > 0 for r in f)] \
                if len(Ys) == 1 else forms
            over[part] = {c for c in grid if all(free(near, Y, height(Y), [x / 2 for x in c]) for Y in Ys)}
        return grid, over, closure(cubes), forms, lo, hi, tunnel

    def test_contacts_are_open_to_one_side(self):
        for cubes, fields, _ in self.cases.values():
            for f in fields:
                self.assertTrue(any(f.escape))
                for a, _ in f.ineqs:
                    self.assertGreaterEqual(sum(x * y for x, y in zip(a, f.escape)), 0)
        self.assertEqual(len(self.cases["plane"][1]), 98)

    def test_free_set_and_homology(self):
        expected = {"plane": {2: [1, 0, 1, 1], 3: [1, 0, 0, 0]}, "three": {2: [1, 0, 0, 0], 3: [1, 0, 1, 1]},
                    "apart": {2: [1, 0, 1, 1], 3: [1, 0, 1, 1]}}
        for name, answers in expected.items():
            grid, over, solid, _, lo, hi, tunnel = self.spaces(name)
            # over the centre exactly the thick curve is free, over the bottom everything but the tunnel, over the rest everything
            self.assertEqual(over["inside"], solid)
            shaft = {c for c in grid if all(2 * t < x < 2 * t + 2 for t, x in zip(tunnel, c))}
            self.assertEqual(over["bottom"], set(grid) - shaft)
            self.assertEqual(over["rest"], set(grid))
            cells = {}
            for c in grid:
                for part, where in ((0, "rest"), (1, "rest"), (3, "rest"), (2, "bottom"), (4, "inside")):
                    if c in over[where]:
                        cells[c + (part,)] = sum(x % 2 for x in c) + SQUARE[part][0]

            def boundary(cell):
                c, part = cell[:3], cell[3]
                for s, f in grid_boundary(c):
                    yield s, f + (part,)
                sign = -1 if sum(x % 2 for x in c) % 2 else 1
                for s, f in SQUARE[part][1]:
                    yield sign * s, c + (f,)
            for c in cells:
                self.assertTrue(all(f in cells for _, f in boundary(c)))
            for p, betti in answers.items():
                found = homology(cells, boundary, p)
                self.assertEqual(found[:4], betti, (name, p))
                self.assertFalse(any(found[4:]))

    def test_rays_and_other_poses(self):
        """once a pose over the open square is free it stays free when Y moves straight outward; nothing else is free"""
        rng = random.Random(5)
        cubes, fields, tunnel = self.cases["plane"]
        forms, (lo, hi), solid = linear(fields), box(cubes), closure(cubes)
        cell = lambda g: tuple(2 * int(x // 1) + (x % 1 != 0) for x in g)
        for _ in range(160):
            g = [rng.choice((F(rng.randint(2 * lo[i], 2 * hi[i]), 2), lo[i] + (hi[i] - lo[i]) * F(rng.randint(0, 97), 97)))
                 for i in range(3)]
            y = [F(rng.randint(-20, 20), 20), F(rng.randint(-20, 20), 20)]
            y[rng.randint(0, 1)] = F(rng.choice((-1, 1)))
            states = [free(forms, [t * x for x in y], height([t * x for x in y]), g) for t in (F(k, 24) for k in range(25))]
            self.assertEqual(states, sorted(states))
            self.assertEqual(states[0], cell(g) in solid)
            in_shaft = all(t < x < t + 1 for t, x in zip(tunnel, g))
            self.assertEqual(states[-1], not (in_shaft and y[1] < F(-1, 2)))
            Y = [F(rng.randint(-30, 30), 20), F(rng.randint(-30, 30), 20)]
            d = height(Y) + rng.choice((-1, 1)) * F(1, rng.choice((1, 10, 1000)))
            self.assertFalse(free(forms, Y, d, g))
            i = rng.randint(0, 2)
            h = list(g)
            h[i] = rng.choice((lo[i] - F(1, 50), hi[i] + F(1, 50)))
            self.assertFalse(free(forms, y, 1, h))
            self.assertFalse(free(forms, [x * F(51, 50) for x in y], F(51, 50), g))
            q, w = pose(Y, d, g)
            self.assertTrue(any(blocked(f, q, w) for f in fields))

    def test_few_directions_see_past_a_curve(self):
        """a polygon of m segments, none in a plane x = constant: at most m of the directions (0, -s, 1) are blocked"""
        rng = random.Random(7)
        for _ in range(40):
            m = rng.randint(3, 7)
            xs = rng.sample(range(-20, 21), m)
            P = [(x, rng.randint(-9, 9), rng.randint(-9, 9)) for x in xs]
            for _ in range(20):
                W = (F(rng.randint(-40, 40), 2), F(rng.randint(-18, 18), 2), F(rng.randint(-18, 18), 2))
                slopes, hits = [F(k, 2 * m + 2) for k in range(m + 1)], 0
                points = set()
                for a, b in zip(P, P[1:] + P[:1]):
                    t = F(W[0] - a[0], b[0] - a[0])
                    if 0 <= t <= 1:
                        points.add((a[1] + t * (b[1] - a[1]) - W[1], a[2] + t * (b[2] - a[2]) - W[2]))
                if (0, 0) in points:
                    continue
                hits = sum(any(u == -s * v for u, v in points) for s in slopes)
                self.assertLessEqual(hits, m)
                self.assertLess(hits, len(slopes))


if __name__ == "__main__":
    unittest.main()
