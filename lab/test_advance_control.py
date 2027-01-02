"""Small reproducible tours and checks for research/departure/advance_control.md."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import cos, dist, hypot, pi, sin, sqrt
from random import Random
import unittest


def blocks(n):
    """Cyclic shifts in wheel coordinates, and their visible directions."""
    k = n // 2
    marks = [tuple(int((i - j) % n < k) for i in range(n)) for j in range(n)]
    steps = [tuple(x - p[-1] for x in p[:-1]) for p in marks]
    return marks, steps


def move(point, direction, m):
    return tuple((x + v) % m for x, v in zip(point, direction))


def challenge(n):
    """Return Euler tour as (grid vertex, edge type) pairs. Use odd n and grid 2n."""
    if n < 3 or n % 2 == 0:
        raise ValueError("An odd number of wheels, at least three, is required.")
    _, steps = blocks(n)
    remaining = {}
    walk = [((0,) * (n - 1), None)]
    tour = []
    while walk:
        point, _ = walk[-1]
        available = remaining.get(point, n)
        if available:
            i = available - 1
            remaining[point] = i
            walk.append((move(point, steps[i], 2 * n), (point, i)))
        else:
            _, edge = walk.pop()
            if edge is not None:
                tour.append(edge)
    return list(reversed(tour))


class AdvanceControl(unittest.TestCase):
    def test_partitions_and_measured_cost(self):
        for n in (3, 5):
            k, ell, m = n // 2, (n + 1) // 2, 2 * n
            tour = challenge(n)
            marks, steps = blocks(n)
            vertices = {v for v, _ in tour}
            self.assertEqual(len(tour), n * len(vertices))
            self.assertEqual(len(set(tour)), len(tour))
            if n == 3:
                self.assertEqual(len(tour), 108)
            point = (0,) * (n - 1)
            costs = [0] * n
            free = 0
            for start, i in tour:
                self.assertEqual(point, start)
                point = move(start, steps[i], m)
                z = steps[i] + (0,)
                mean = sum(z) / n
                free += sqrt(sum((x - mean) ** 2 for x in z)) / m
                for j, t in enumerate(z):
                    costs[j] += sqrt(sum((x - t) ** 2 for x in z)) / m
            self.assertEqual(point, (0,) * (n - 1))
            for cost in costs:
                self.assertAlmostEqual(cost / free, (sqrt(k) + sqrt(ell)) / sqrt(n))

            # Every edge belongs to one short polygon and one long straight loop.
            # A random hidden phase per vertex and integer edge windings test
            # both integrality identities, independently of how the lift was chosen.
            rng = Random(101)
            phase = {v: rng.randrange(m) for v in sorted(vertices)}
            scaled = {}
            for v, i in tour:
                w = move(v, steps[i], m)
                scaled[v, i] = phase[w] - phase[v] + m * rng.randint(-1, 1) + marks[i][-1]
            short = set(tour)
            for start in vertices:
                point = start
                total = 0
                for i in range(n):
                    short.remove((point, i))
                    total += scaled[point, i]
                    point = move(point, steps[i], m)
                self.assertEqual(point, start)
                self.assertEqual((total - k) % m, 0)
            self.assertFalse(short)
            long = set(tour)
            for start, i in tour:
                if (start, i) not in long:
                    continue
                point = start
                total = 0
                for _ in range(m):
                    long.remove((point, i))
                    total += scaled[point, i]
                    point = move(point, steps[i], m)
                self.assertEqual(point, start)
                self.assertEqual(total % m, 0)
            self.assertFalse(long)

    def test_scalar_estimates(self):
        self.assertLess(20 - 10 * (sqrt(4 / 5) + sqrt(6 / 5)), 0.102)
        self.assertGreater(1 / sqrt(2) - 1.5 * 0.0204 / (2 * sqrt(2)) - 0.0102, 0.68)
        self.assertLess(0.68 ** (-1 / 3), 1.14)
        self.assertLess(sqrt(0.0204 / 4), 0.072)
        self.assertGreater(sqrt(1.09**2 - 1) * (1 / 1.14 - 0.708), 0.072)
        rng = Random(319)
        for n in range(3, 102, 2):
            k, ell = n // 2, (n + 1) // 2
            for winding in (1, 2, 3, 50):
                q = 2 * n * winding
                self.assertGreater(k * q * q - 2 * q * sqrt(k * ell**3) + k**2 * ell, 0)
            for _ in range(12):
                z = [rng.gauss(0, 1) for _ in range(n)]
                mean = sum(z) / n
                centered = [x - mean for x in z]
                var = sum(x * x for x in centered) / n
                ratio = sum(sqrt(1 + x * x / var) for x in centered) / n
                self.assertLessEqual(ratio, (sqrt(k) + sqrt(ell)) / sqrt(n))

    def test_stop_erases_position(self):
        # Integer ticks, stops at 0 and 100. Every trace hits amplitude 10
        # for the first time on its last sample, including reversals.
        for sign in (-1, 1):
            for prefix in product((-7, -2, 3, 8), repeat=3):
                inputs = (0,) + prefix + (10 * sign, 0)
                starts = range(90, 101) if sign > 0 else range(11)
                positions = list(starts)
                for before, after in zip(inputs, inputs[1:]):
                    positions = [min(100, max(0, x + after - before)) for x in positions]
                self.assertEqual(len(set(positions)), 1)
                self.assertNotEqual(positions, list(starts))

    def test_nested_subdivision(self):
        triangle = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        for depth in range(24):
            a, b, c = triangle
            boundary = ((a, b), (b, c), (c, a))
            ab, bc, ca = [tuple(Fraction(x + y, 2) for x, y in zip(u, v)) for u, v in boundary]
            children = ((a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca))
            counts = Counter()
            for tri in children:
                for u, v in zip(tri, tri[1:] + tri[:1]):
                    self.assertAlmostEqual(dist(u, v), sqrt(2) / 2 ** (depth + 1))
                    counts[tuple(sorted((u, v)))] += 1
            self.assertEqual(Counter(counts.values()), {1: 6, 2: 3})
            triangle = children[depth % 4]

    def test_polar_frame_cost(self):
        theta = pi / 3
        length = 2 * pi * sin(theta)
        spin = 2 * pi * cos(theta)
        self.assertAlmostEqual(length, pi * sqrt(3))
        for extra in range(-3, 4):
            self.assertGreaterEqual(hypot(length, spin + 2 * pi * extra), 2 * pi - 1e-12)
        # Midpoint quadrature with a sin(theta) area weight. After multiplying
        # the speed by this weight the integrand stays bounded near the poles.
        n = 100
        mean = 0
        for i in range(n):
            theta = pi * (i + 0.5) / n
            speeds = [hypot(sin(theta), cos(theta) * cos(2 * pi * j / n)) for j in range(n)]
            self.assertLessEqual(sum(speeds) / n, hypot(sin(theta), cos(theta) / sqrt(2)) + 1e-12)
            mean += sum(speeds) * pi / (2 * n**2)
        self.assertGreater(mean, 2 / sqrt(3))
        self.assertLess(mean, pi * sqrt(3) / 4)


if __name__ == "__main__":
    unittest.main()
