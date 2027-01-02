"""Independent finite checks for research/travel/fold_budget.md, with no data files."""
from itertools import combinations, product
from math import acos, asin, cos, sin, sqrt
import unittest


DROP = 1 / 8
SHORT = 1 / 20
LONG = 1 / 4
LIMIT = 1.4
RADIUS = 0.003


def min_drop(b, units, last):
    """Optimize by splitting off the final bend, without the multiplier formula."""
    def unit_drop(total):
        return units * (1 - cos(total / units))

    if not last:
        return unit_drop(b)
    if not units:
        return last * (1 - cos(b))

    def drop(terminal):
        return unit_drop(b - terminal) + last * (1 - cos(terminal))

    lo, hi = 0, b
    for _ in range(72):
        x, y = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        if drop(x) < drop(y):
            hi = y
        else:
            lo = x
    return drop((lo + hi) / 2)


def signed_complex(b, last):
    """Enumerate each signed support whose entire face is safe at this budget."""
    cells = [[] for _ in range(4)]
    for size in range(1, 5):
        for indices in combinations(range(1, 5), size):
            n = size - (4 in indices)
            if min_drop(b, n, last if 4 in indices else 0) >= DROP:
                cells[size - 1].extend(product(*[(i, -i) for i in indices]))
    return cells


def rank(columns):
    pivots = {}
    for col in columns:
        while col:
            i = col.bit_length()
            if i not in pivots:
                pivots[i] = col
                break
            col ^= pivots[i]
    return len(pivots)


def boundary(cells, dim):
    rows = {face: i for i, face in enumerate(cells[dim - 1])}
    return [sum(1 << rows[face] for face in combinations(s, dim)) for s in cells[dim]]


def betti(cells):
    ranks = [0] + [rank(boundary(cells, dim)) for dim in (1, 2, 3)] + [0]
    return tuple(len(level) - ranks[i] - ranks[i + 1] for i, level in enumerate(cells))


def image_rank(early, late, dim):
    """Rank on reduced homology over GF(2), using the inclusion matrix."""
    if not early[dim]:
        return 0
    # A late boundary supported entirely on the early cells is an early cycle.
    if dim:
        cycles = len(early[dim]) - rank(boundary(early, dim))
    else:
        cycles = len(early[0]) - 1
    if dim == len(late) - 1:
        return cycles
    early_cells = set(early[dim])
    outside = sum(1 << i for i, s in enumerate(late[dim]) if s not in early_cells)
    columns = boundary(late, dim + 1)
    overlap = rank(columns) - rank(c & outside for c in columns)
    return cycles - overlap


def predicted_rank(early, late, dim):
    """Count live bars by their birth support and first missing link."""
    total = 0
    for indices in combinations(range(1, len(early) + 1), dim + 1):
        if indices not in early[dim]:
            continue
        if len(indices) == len(early):
            total += 1
            continue
        p = next(i for i in range(1, len(early) + 1) if i not in indices)
        if tuple(sorted((*indices, p))) not in late[dim + 1]:
            total += 2 ** (len(indices) - p + 1)
    return total


def tip(x, angles, last):
    z = LONG - last
    y = 0
    for length, angle in zip((1, 1, 1, last), angles, strict=True):
        y += length * sin(angle)
        z += length * cos(angle)
    return x, y, z


def activation(lengths, a):
    # Rationalization avoids loss from subtracting two nearly equal lengths.
    lo, hi = 0, min(lengths)
    for _ in range(60):
        h = (lo + hi) / 2
        if sum(h * h / (length + sqrt(length * length - h * h)) for length in lengths) < a:
            lo = h
        else:
            hi = h
    return sum(asin(hi / length) for length in lengths)


class FoldBudgetTest(unittest.TestCase):
    def test_published_thresholds(self):
        for units, last, t in (
            (1, 0, 0.505361), (2, 0, 0.710842), (3, 0, 0.869061),
            (0, LONG, 1.047198), (1, LONG, 1.152450),
            (2, LONG, 1.251148), (3, LONG, 1.343944),
        ):
            self.assertLess(min_drop(t - 0.0000005, units, last), DROP)
            self.assertGreater(min_drop(t + 0.0000005, units, last), DROP)
        self.assertLess(min_drop(LIMIT, 0, SHORT), DROP)
        self.assertLess(2 * SHORT, DROP)

    def test_signed_boundaries(self):
        for b, expected in (
            (0.49, (0, 0, 0, 0)), (0.60, (6, 0, 0, 0)),
            (0.80, (1, 7, 0, 0)), (0.95, (1, 0, 1, 0)),
            (1.10, (3, 0, 1, 0)), (1.20, (1, 10, 1, 0)),
            (1.30, (1, 0, 15, 0)), (1.40, (1, 0, 0, 1)),
        ):
            self.assertEqual(betti(signed_complex(b, LONG)), expected)
            self.assertEqual(betti(signed_complex(b, SHORT)),
                             (1, 0, 1, 0) if b >= 1 else expected)

    def test_interval_rule_including_ties(self):
        budgets = (0.49, 0.60, 0.80, 0.95, 1.10, 1.20, 1.30, 1.40)
        for last in (SHORT, LONG):
            self.check_maps([signed_complex(b, last) for b in budgets])
        # Five distinct lengths. In binary support order all 31 stages occur.
        levels = []
        cells = [[] for _ in range(5)]
        for mask in range(1, 32):
            indices = [i + 1 for i in range(5) if mask & (1 << i)]
            cells[len(indices) - 1].extend(product(*[(i, -i) for i in indices]))
            levels.append([tuple(row) for row in cells])
        self.check_maps(levels)

    def check_maps(self, levels):
        for i, early in enumerate(levels):
            for late in levels[i:]:
                for dim in range(len(early)):
                    self.assertEqual(image_rank(early, late, dim),
                                     predicted_rank(early, late, dim))

    def test_original_sphere_is_the_class_killed(self):
        for last, b in product((SHORT, LONG), (0.95, 1.10, 1.20, 1.30, 1.40)):
            cells = signed_complex(b, last)
            cycle = sum(1 << i for i, tri in enumerate(cells[2]) if abs(tri[-1]) == 3)
            self.assertEqual(cycle.bit_count(), 8)
            rim = 0
            for i, col in enumerate(boundary(cells, 2)):
                if cycle & (1 << i):
                    rim ^= col
            self.assertEqual(rim, 0)
            fill = boundary(cells, 3)
            self.assertEqual(rank(fill + [cycle]) == rank(fill), last == LONG and b == LIMIT)

    def test_cap_clearance_and_equal_optimal_tips(self):
        self.assertLess(2 * RADIUS, SHORT * cos(LIMIT))
        theta = acos(1 - DROP)
        for link, sign in product(range(3), (1, -1)):
            # Bend partly on approach and finish before crossing into the slab.
            for x in (-3, -2.6, -2, -1, 0, 1, 2, 2.7, 3):
                angles = [0] * 4
                angles[link] = sign * theta * min(1, 3 - abs(x))
                short = tip(x, angles, SHORT)
                long = tip(x, angles, LONG)
                for a, b in zip(short, long, strict=True):
                    self.assertAlmostEqual(a, b)
                if abs(x) < 2:
                    self.assertAlmostEqual(short[2] + RADIUS, 3 + LONG + RADIUS - DROP)
        for last in (SHORT, LONG):
            for offset in (-0.001, 0, 0.001):
                z = tip(0, (theta + offset, 0, 0, 0), last)[2]
                self.assertEqual(z > 3 + LONG - DROP + 1e-12, offset < 0)

    def test_six_link_example_hits_every_support(self):
        lengths = tuple(2 ** -i for i in range(6))
        prices = []
        for mask in range(1, 64):
            support = [length for i, length in enumerate(lengths) if mask & (1 << i)]
            prices.append(activation(support, 1e-6))
        self.assertTrue(all(a < b for a, b in zip(prices, prices[1:])))
        self.assertLess(prices[-1], LIMIT)


if __name__ == "__main__":
    unittest.main()
