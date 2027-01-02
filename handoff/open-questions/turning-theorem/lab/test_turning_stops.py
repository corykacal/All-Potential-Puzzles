"""Checks for lab/turning_stops.py. See research/universal/turning_stops.md.

Run with python -B lab/test_turning_stops.py. Python 3.10+, standard library. About one minute.
"""

from fractions import Fraction as F
from math import acos, cos, degrees, pi, radians, sin
import random
import unittest

if __package__:
    from .turning_stops import (Position, Q5, angle, classes, dot, helicopter, q5, stops_between, systems, table)
else:
    from turning_stops import (Position, Q5, angle, classes, dot, helicopter, q5, stops_between, systems, table)


def whole(rows):
    return [tuple(map(q5, r)) for r in rows]


def near_stops(axes, i, metric):
    """Stops of turn i when only the nearest axes reach into its cap."""
    return sorted(round(angle(s), 4) for s in stops_between(axes, i, *[next(iter(classes(axes, i, metric).values()))] * 2, metric))


def flat(p, i, step, tol):
    """Turns opened by turn i at every multiple of a small step, by the history check alone."""
    hits = {}
    for n in range(int(360 / step)):
        q = Position.__new__(Position)
        q.caps, q.history = p.caps, p.history + [(i, radians(n * step))]
        for j in range(len(p.caps)):
            if not p.free(i, j) and q.crossed(j, 41) < tol:
                hits.setdefault(j, []).append(n * step)
    return hits


class TurningStops(unittest.TestCase):
    def test_helicopter_list_is_exact(self):
        axes = systems()["cube edges, octahedron edges"]
        for i in range(12):
            others = [k for k in range(12) if dot(axes[i], axes[k]) != 2 and dot(axes[i], axes[k]) != -2]
            found = {(s[0], s[1]) for s in stops_between(axes, i, others, others)}
            self.assertEqual(found, {(q5(1), 0), (q5(-1), 0), (q5(F(1, 3)), 1), (q5(F(1, 3)), -1),
                                     (q5(F(-1, 3)), 1), (q5(F(-1, 3)), -1)})

    def test_published_stops(self):
        """Stops that designers have published for other puzzles."""
        prism = whole([(2, 0, 1), (-1, 1, 1), (-1, -1, 1), (2, 0, -1), (-1, 1, -1), (-1, -1, -1)])
        want = sorted(x for c in (1 / 8, -3 / 4) for x in (round(degrees(acos(c)), 4), -round(degrees(acos(c)), 4)))
        self.assertEqual(near_stops(prism, 0, (1, 3, 3)), sorted(want + [0.0]))
        h = F(3, 2)
        six = whole([(2, 0, 1), (-1, 1, 1), (-1, -1, 1), (2, 0, -1), (-1, 1, -1), (-1, -1, -1),
                     (h, h, 0), (-3, 0, 0), (h, -h, 0)])
        self.assertEqual({len(near_stops(six, i, (1, 3, 5))) for i in range(6)}, {7})
        self.assertEqual({len(near_stops(six, i, (1, 3, 5))) for i in range(6, 9)}, {6})
        first = min(angle(s) for r in table() if r["system"].startswith("icosahedron") for s in r["between"])
        self.assertAlmostEqual(first, 44.477512, places=6)

    def test_every_axis_of_a_system_gives_the_same_list(self):
        for axes in systems().values():
            lists = set()
            for i in range(len(axes)):
                lists.add(tuple((c, frozenset((s[0], s[1]) for s in stops_between(axes, i, m, m)))
                                for c, m in classes(axes, i).items() if c * c != 1))
            self.assertEqual(len(lists), 1)

    def test_scan_finds_no_other_stop_from_the_start(self):
        """Every multiple of 0.1 degrees is tried. Near misses must sit next to a listed angle."""
        for name, radius in (("cube edges, octahedron edges", 36), ("cube corners, octahedron faces", 40),
                             ("icosahedron faces, dodecahedron corners", 38), ("tetrahedron faces or corners", 60)):
            caps = [(tuple(map(float, a)), cos(radians(radius))) for a in systems()[name]]
            p = Position(caps)
            self.same_as_scan(p, 0, 0.1)

    def same_as_scan(self, p, i, step):
        listed = p.next_stops(i)
        hits = flat(p, i, step, 0.6 * radians(step))
        for j, angles in hits.items():
            for t in angles:
                gap = min((abs((t - s + 180) % 360 - 180) for s, js in listed.items() if j in js), default=999)
                self.assertLess(gap, 20 * step, (j, t))
        for s, js in listed.items():
            q = Position.__new__(Position)
            q.caps, q.history = p.caps, p.history + [(i, radians(s))]
            for j in js:
                self.assertLess(q.crossed(j), 1e-6)
                self.assertTrue(any(abs((t - s + 180) % 360 - 180) < 20 * step for t in hits.get(j, [])))

    def test_later_positions(self):
        """Random plays that stop anywhere, also halfway. Arcs and history must agree on every turn."""
        rng = random.Random(7)
        for radius in (36, 50):
            for _ in range(12):
                p = helicopter(radius)
                for _ in range(7):
                    for j in range(12):
                        self.assertEqual(p.is_open(j), p.crossed(j) < 1e-5)
                    i = rng.choice([j for j in range(12) if p.is_open(j)])
                    stops = [t for t in p.next_stops(i) if t]
                    t = rng.choice(stops) if stops and rng.random() < 0.9 else rng.uniform(-180, 180)
                    p = p.turned(i, radians(t))
                    self.assertLessEqual(len(p.circles), 12 * 2 ** len(p.history))

    def test_scan_in_later_positions(self):
        rng = random.Random(3)
        for _ in range(3):
            p = helicopter()
            for _ in range(4):
                i = rng.choice([j for j in range(12) if p.is_open(j) and len(p.next_stops(j)) > 1])
                p = p.turned(i, radians(rng.choice([t for t in p.next_stops(i) if t])))
            i = rng.choice([j for j in range(12) if p.is_open(j)])
            self.same_as_scan(p, i, 0.2)

    def test_largest_list(self):
        """Axes at one distance whose angles around axis 0 have all differences different."""
        ruler = (0, 1, 4, 9, 15, 22, 32, 34)
        caps = [((0.0, 0.0, 1.0), 0.8)] + [
            ((sin(0.9) * cos(radians(3 * x)), sin(0.9) * sin(radians(3 * x)), cos(0.9)), 0.8) for x in ruler]
        m = len(caps)
        self.assertEqual(len(Position(caps).next_stops(0)), (m - 1) * (m - 2) + 1)

    def test_numbers(self):
        x = Q5(F(1, 3), F(-2, 5))
        self.assertEqual(x / x, 1)
        self.assertEqual((x * x).sign(), 1)
        self.assertEqual(x.sign(), -1)


if __name__ == "__main__":
    unittest.main()
