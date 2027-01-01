"""Independent permutation checks and finite projective fiber counts."""

from collections import Counter
from itertools import product
import unittest

import power_simple as kit


def action(g):
    a, b, c, d = g
    p = kit.P
    result = []
    for t in range(p+1):
        top, bottom = (a, c) if t == p else (a*t+b, c*t+d)
        result.append(p if bottom % p == 0 else top*pow(bottom, -1, p) % p)
    return tuple(result)


def compose(a, b):
    return tuple(a[i] for i in b)


def orbit(g):
    states = [tuple(range(len(g)))]
    while True:
        new = compose(states[-1], g)
        if new == states[0]:
            return states
        states.append(new)


class PowerSimple(unittest.TestCase):
    def test_all_products_on_110_slots(self):
        x, y = action(kit.X), action(kit.Y)
        xy = compose(x, y)
        a, b, c = map(orbit, (x, y, xy))
        self.assertEqual((len(a), len(b), len(c)), kit.ORDERS)
        self.assertEqual(c[-1], action(kit.Z))
        table = {}
        sizes = Counter()
        for key, g in kit.five_table().items():
            slots = action(g)
            choices = kit.addresses(g)
            self.assertTrue(choices)
            self.assertEqual(choices, kit.addresses(tuple(-x for x in g)))
            for t in choices:
                self.assertEqual(compose(compose(a[t % 54], b[t % 109]), c[-t % 55]), slots)
            sizes[len(choices)] += 1
            table[key] = slots
        self.assertEqual(sizes, {1: 20, 2: 40})
        self.assertEqual(len(set(table.values())), 60)
        for r, s in product(table, repeat=2):
            self.assertEqual(compose(table[r], table[s]), table[compose(r, s)])

    def test_whole_period(self):
        targets = {g: [] for g in kit.five_table().values()}
        counts = Counter()
        a = b = c = kit.I
        for t in range(kit.PERIOD):
            g = kit.project(kit.mul(kit.mul(a, b), c))
            counts[g] += 1
            if g in targets:
                targets[g].append(t)
            a, b, c = kit.mul(a, kit.X), kit.mul(b, kit.Y), kit.mul(c, kit.Z)
        self.assertEqual(Counter(counts.values()), {1: 169290, 2: 77220})
        self.assertEqual(kit.spectrum(109, 21, 40), (400950, 169290, 77220))
        for g, expected in targets.items():
            self.assertEqual(kit.addresses(g), expected)

    def test_small_primes(self):
        for p in (5, 7, 11, 13, 17, 19):
            n, m = (p-1)//2, (p+1)//2
            cases = 0
            for x, z in product(range(p), repeat=2):
                try:
                    expected = kit.spectrum(p, x, z)
                except ValueError:
                    continue
                cases += 1
                b, c = (1, (x-z) % p, 0, 1), (0, p-1, 1, z)
                a = kit.inverse(kit.mul(b, c, p), p)
                counts = Counter(
                    kit.project(kit.mul(kit.mul(i, j, p), k, p), p)
                    for i, j, k in product(kit.powers(a, n, p), kit.powers(b, p, p), kit.powers(c, m, p))
                )
                hist = Counter(counts.values())
                self.assertLessEqual(max(hist), 2)
                self.assertEqual((2*n*m*p-len(counts), hist[1], hist[2]), expected)
            self.assertGreater(cases, 0)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            kit.addresses((0, 0, 0, 0))
        with self.assertRaises(ValueError):
            kit.spectrum(109, 40, 21)


if __name__ == "__main__":
    unittest.main()
