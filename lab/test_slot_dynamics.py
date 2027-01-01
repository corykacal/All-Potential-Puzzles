"""Independent geometric and combinatorial checks on the parabolic-gate records."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .convex_words import Gate
    from .slot_dynamics import RESET, challenge, coordinate, level, minimum, route, samples
else:
    from convex_words import Gate
    from slot_dynamics import RESET, challenge, coordinate, level, minimum, route, samples


def relaxation(r, mesh=None, inner=False):
    # A supporting tangent at s has height (2*s*w-s*s)/4.
    # Include tangent 0 and intersections between consecutive tangent lines.
    sites = {"A": {F(0)}, "C": {F(0), F(1)}}
    if mesh is None:
        for letter, w, _ in samples(r):
            if letter in sites:
                sites[letter].add(w)
    else:
        sites = {c: {F(i, mesh) for i in range(mesh+1)} for c in "AC"}
    windows = []
    for letter in "ABCD":
        if letter in sites:
            s = sorted(sites[letter])
            local = [(0, 0), *[((a+b)/2, a*b/4) for a, b in zip(s, s[1:])],
                     (1, (2*s[-1]-s[-1]**2)/4), (1, 1), (0, 1)]
            if inner:
                local = [(w, w*w/4) for w in s] + [(1, 1), (0, 1)]
        else:
            local = [(0, 0), (1, 0), (1, F(1, 2))]
        # The tangent intersection can lie outside the true opening.
        windows.append([{"A": (4-w, 3+z), "B": (1+z, 3+w),
                         "C": (1+w, 2-z), "D": (4-z, 2-w)}[letter]
                        for w, z in local])
    return Gate(windows, [[1, 1]], [1])


def histogram(record, k):
    return Counter(record[i:i+k] for i in range(len(record)-k+1))


def grid_minimum(r, penalize):
    """Direct shortest path on a finite sample grid, with one pose penalty per visit."""
    def distance(p, q):
        return abs(p[0]-q[0]) + abs(p[1]-q[1])

    grid = [F(k, 4) for k in range(5)]
    choices = {}
    for letter in "ABCD":
        choices[letter] = {(s, z) for s, z in product(grid, repeat=2)
                           if (4*z >= s*s if letter in "AC" else 2*z <= s)}
    record = list(samples(r))
    for letter, s, z in record:
        choices[letter].add((s, z))
    costs = {(0, 0): F(0)}
    for i, (letter, _, goal) in enumerate(record):
        new = {}
        for s, z in choices[letter]:
            p = coordinate(letter, s, z)
            new[p] = min(c + distance(p, q) for q, c in costs.items()) + penalize(i, z, goal)
        costs = new
    return len(record)+2 + min(c+sum(p) for p, c in costs.items())


class ParabolicMemory(unittest.TestCase):
    def test_continuous_tangent_lower_bounds(self):
        for blocks in ((0,), (1,), (2,), (1, 1), (0, 2)):
            with self.subTest(blocks=blocks):
                path = route(blocks)
                lp = relaxation(max(blocks)).solve(["ABCD".index(c)+1 for c in path["record"]])
                self.assertEqual(lp["costs"], (path["price"],))

    def test_polygon_brackets(self):
        for m in (1, 2, 4):
            word = [1, 2, 3, 4, 1]
            outer = relaxation(1, m).solve(word)["costs"][0]
            inner = relaxation(1, m, inner=True).solve(word)["costs"][0]
            self.assertLess(outer, minimum(1))
            self.assertGreater(inner, minimum(1))
            self.assertLessEqual(inner-outer, F(len(word), 4*m*m))

    def test_exponents_and_prefixes(self):
        for r in range(7):
            path = route([r])
            self.assertEqual(path["price"], minimum(r))
            self.assertEqual(path["price"].denominator.bit_length(), 6*4**r-4)
            self.assertEqual(path["poses"][-1][1], 3 + level(2*r))
        for cutoff in range(6):
            poses = set()
            for r in range(7):
                price = route([r], cutoff)["price"]
                self.assertLessEqual(minimum(r), price)
                self.assertLessEqual(price, minimum(r) + level(cutoff))
                poses.update(samples(r, cutoff))
            self.assertLessEqual(len(poses), 2*cutoff+6)

    def test_initial_challenge(self):
        feasible = route([1, 1], cutoff=1)
        self.assertEqual(feasible["price"], F(2945, 64))
        self.assertLess(feasible["price"] + F(1, 10), F(369, 8))
        self.assertLess(feasible["price"] + 22*F(1, 256)+F(1, 64), F(369, 8))
        self.assertGreater(route([0, 2])["price"] - 22*F(1, 256)-F(1, 64), F(369, 8))
        self.assertGreater(route([0, 2])["price"] - F(1, 10), F(369, 8))
        self.assertEqual(challenge(2, F(1, 10))["copies"], 209716)

    def test_stability_on_grid(self):
        r = 1
        for pos in range(4*r+1):
            lower = grid_minimum(r, lambda i, z, goal: -abs(z-goal) if i == pos else 0)
            self.assertEqual(lower, minimum(r))
        bound = grid_minimum(r, lambda i, z, goal: 2*(z-goal)*((i == 0)-(i == 4*r)))
        self.assertEqual(bound, minimum(r))

    def test_balance_and_resets(self):
        for count in (2, 3, 4):
            best = {}
            for blocks in product(range(4), repeat=count):
                expected = sum(map(minimum, blocks)) - (count-1)*RESET
                got = route(blocks)["price"]
                self.assertEqual(got, expected)
                best[sum(blocks)] = min(got, best.get(sum(blocks), got))
            for blocks in product(range(4), repeat=count):
                price = sum(map(minimum, blocks)) - (count-1)*RESET
                self.assertEqual(price == best[sum(blocks)], max(blocks)-min(blocks) <= 1)

    def test_local_agreement_and_noise(self):
        for r in range(1, 5):
            for error in (0, F(1, 10), F(5, 4)):
                pair = challenge(r, error)
                d, copies = pair["single_gap"], pair["copies"]
                self.assertGreater(d, F(49, 50) * level(2*r-2))
                self.assertLess(d, level(2*r-2))
                self.assertGreater(copies*d, 2*error)
                self.assertLessEqual((copies-1)*d, 2*error)
            for t in (1, 2, 3):
                x, y = [route(block*t) for block in pair["blocks"]]
                self.assertEqual(y["price"]-x["price"], t*d)
                a, b = x["record"], y["record"]
                k = pair["match_through"]
                self.assertEqual(a[:k-1], b[:k-1])
                self.assertEqual(a[-(k-1):], b[-(k-1):])
                for j in range(1, k+1):
                    self.assertEqual(histogram(a, j), histogram(b, j))
                self.assertNotEqual(histogram(a, k+1), histogram(b, k+1))

    def test_shared_profile_changes(self):
        # The two profiles below narrow both kinds of opening.
        profiles = ((lambda u: (1+u+2*u*u)/12, lambda u: u/2-u*u/8),
                    (lambda u: u/3, lambda u: u/3))
        for g, h in profiles:
            prices = []
            for r in range(4):
                points = [(0, 0)]
                s = F(1)
                for j in range(2*r+1):
                    a = g(s)
                    points.append(coordinate("AC"[j % 2], s, a))
                    if j < 2*r:
                        s = h(a)
                        points.append(coordinate("BD"[j % 2], a, s))
                points.append((0, 0))
                travel = sum(abs(x-y) for p, q in zip(points, points[1:])
                             for x, y in zip(p, q))
                prices.append(travel + 4*r + 3)
            self.assertTrue(all(2*y < x+z for x, y, z in
                                zip(prices, prices[1:], prices[2:])))

        for scale, slope in product((F(1, 8), F(1, 4), F(1, 3)), (F(1, 3), F(2, 3))):
            a = [scale]
            for _ in range(6):
                a.append(scale * (slope*a[-1])**2)
            prices = [2*((1-slope)*sum(a[:m]) + a[m]) for m in (0, 2, 4, 6)]
            for r in (1, 2):
                gap = prices[r-1]+prices[r+1]-2*prices[r]
                self.assertGreater(gap, a[2*r-2] / 5)
                self.assertGreater(gap, F(72, 5*576**(2**(2*r-2))))


if __name__ == "__main__":
    unittest.main()
