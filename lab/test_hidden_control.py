"""Exact examples from research/departure/hidden_control.md. No geometry or motor simulation."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
import unittest


def two_handle_minima(n, laps, bound):
    """All minimizers of x² + y² with 2x + ny = laps, within the squared bound."""
    answers = []
    for y in range(-isqrt(bound), isqrt(bound) + 1):
        x, remainder = divmod(laps - n * y, 2)
        if remainder or x * x + y * y > bound:
            continue
        if x * x + y * y < bound:
            answers.clear()
            bound = x * x + y * y
        answers.append((x, y))
    return answers


def free_squared(x, y):
    # Minimum over real k of (x-k)² + (y-k)² + k² occurs at k = (x+y)/3.
    k = Fraction(x + y, 3)
    return (x - k) ** 2 + (y - k) ** 2 + k**2


def cheap_lifts(x, y):
    """All integer lifts whose travel factor on a straight loop is below sqrt(3)."""
    bound = 3 * free_squared(x, y)
    radius = isqrt(int(bound))
    return {
        (x - k, y - k, k)
        for k in range(-radius, radius + 1)
        if (x - k) ** 2 + (y - k) ** 2 + k**2 < bound
    }


class TestHiddenControl(unittest.TestCase):
    def test_one_vs_every_return(self):
        for n in range(3, 32, 2):
            lap_cost_squared = ((n - 1) // 2) ** 2 + 1
            laps = 4 + n * n
            self.assertEqual(two_handle_minima(n, 1, lap_cost_squared), [((1 - n) // 2, 1)])
            self.assertEqual(two_handle_minima(n, laps, laps), [(2, n)])
            if n == 5:
                self.assertEqual(laps * lap_cost_squared, 145)
        # An even second coefficient makes an odd winding impossible.
        self.assertEqual(two_handle_minima(4, 1, 100), [])

    def test_three_loops(self):
        a, b, diagonal = (1, 0), (0, 1), (1, 1)
        directions = (a, b, diagonal)
        for direction in directions:
            self.assertEqual(free_squared(*direction), Fraction(2, 3))
        self.assertEqual(cheap_lifts(*a), {(1, 0, 0)})
        self.assertEqual(cheap_lifts(*b), {(0, 1, 0)})
        self.assertEqual(cheap_lifts(*diagonal), {(0, 0, 1)})
        for first, second in product(cheap_lifts(*a), cheap_lifts(*b)):
            self.assertNotIn(tuple(x + y for x, y in zip(first, second)), cheap_lifts(*diagonal))

        # Edges are (start, direction) modulo size, with a separate signed multiplicity.
        size = 5
        self.assertLess(3 * 3**2 * free_squared(*a) / size**2, 1)

        def step(start, direction):
            return tuple((x + y) % size for x, y in zip(start, direction))

        def triangle(start, first, second):
            middle = step(start, first)
            self.assertEqual(step(middle, second), step(start, diagonal))
            return Counter({(start, first): 1, (middle, second): 1, (start, diagonal): -1})

        boundary = Counter()
        edges = set()
        for i, j in product(range(size), repeat=2):
            lower = triangle((i, j), a, b)
            upper = triangle((i, j), b, a)
            edges.update(lower)
            edges.update(upper)
            if i >= j:
                boundary.update(lower)
            if i > j:
                boundary.subtract(upper)
        self.assertEqual(len(edges), 75)

        # Explicit tour, with each marked loop in one pass. Each directed edge is
        # visited by a small excursion from the origin and a reverse approach.
        walk = []
        for direction in directions:
            walk.extend([direction] * size)
        for (i, j), direction in sorted(edges):
            approach = [a] * i + [b] * j + [direction]
            walk.extend(approach)
            walk.extend((-x, -y) for x, y in reversed(approach))

        position = (0, 0)
        visited = set()
        loops = Counter()
        for index, direction in enumerate(walk):
            if direction in directions:
                visited.add((position, direction))
            if index < 3 * size:
                loops[position, direction] += -1 if direction == diagonal else 1
            position = step(position, direction)
        self.assertEqual(position, (0, 0))
        self.assertEqual(visited, edges)
        self.assertEqual(boundary, loops)

    def test_matching_upper_bound(self):
        for x, y in product(range(-12, 13), repeat=2):
            self.assertEqual(3 * free_squared(x, y) - (x * x + y * y), (x - y) ** 2)
            choices = [(x, y, 0), (x - y, 0, y), (0, y - x, x)]
            for a, b, c in choices:
                self.assertEqual((a + c, b + c), (x, y))
            total = sum(a * a + b * b + c * c for a, b, c in choices)
            self.assertEqual(total, 6 * free_squared(x, y))

    def test_shared_drive(self):
        for d in range(1, 19):
            n = d + 1
            axis = [1] + [0] * d
            diagonal = [1] * d + [0]
            split = [1] * (n // 2) + [0] * (n - n // 2)
            for z in (axis, diagonal, split, [i * i - d for i in range(d)] + [0]):
                mean = Fraction(sum(z), n)
                free = sum((v - mean) ** 2 for v in z)
                costs = [sum((v - t) ** 2 for v in z) for t in z]
                self.assertEqual(sum(costs), 2 * n * free)
                if z == diagonal:
                    self.assertEqual(costs[-1], n * free)
                if z == axis:
                    self.assertEqual(costs[0], n * free)
                if n % 2 == 0 and z == split:
                    self.assertEqual(mean, Fraction(1, 2))
                    self.assertEqual(min(costs), 2 * free)


if __name__ == "__main__":
    unittest.main()
