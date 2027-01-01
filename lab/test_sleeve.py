"""Two Laps. Check the actual pivot geometry and exhaust short orders."""
from fractions import Fraction as Q
from itertools import product
import unittest

if __package__:
    from .sleeve import KIT, best, forbidden, limit, orders, pose, profile, radius, sweep
else:
    from sleeve import KIT, best, forbidden, limit, orders, pose, profile, radius, sweep


PIVOT = {"L": (2, 0), "H": (2, 1), "R": (Q(2, 3), Q(2, 3))}
CALM = "LRLRRH"


class TestSleeve(unittest.TestCase):
    def test_two_challenges(self):
        stock = list(orders(KIT))
        self.assertEqual(len(stock), 10)
        calm = {w for w in stock if radius(profile(w), 0) <= Q(5, 16)}
        rough = {w for w in stock if limit(profile(w)) >= Q(1, 10)}
        self.assertEqual(calm, {CALM})
        self.assertEqual(rough, {KIT})
        self.assertEqual(radius(profile(CALM), 0), Q(3, 10))
        self.assertEqual(radius(profile(KIT), Q(1, 10)), Q(153, 325))
        self.assertEqual(sorted(limit(profile(w)) for w in stock)[-2:],
                         [Q(13, 145), Q(3, 25)])

    def test_first_jam(self):
        for i, setting in enumerate(sweep(CALM)):
            x = pose(CALM, [Q(d, 10) for d in setting])
            if not all(0 <= v <= 1 for v in x):
                self.assertEqual(i, 4)
                self.assertEqual(setting, (1, -1, -1, 1, 1, 1))
                self.assertEqual(x[4], Q(133, 130))
                return
        self.fail("expected a stop at post 4")

    def test_sweep_covers_exactly_the_extrema(self):
        # Certify all candidate poses against the geometry itself. Since each
        # ring has a unique pose, a collinear candidate is the physical one.
        for n in (3, 4):
            for word in product(PIVOT, repeat=n):
                endpoints = {}
                for setting in product((-1, 1), repeat=n):
                    displacements = [Q(d, 10) for d in setting]
                    x = pose(word, displacements)
                    for i, card in enumerate(word):
                        a, b = PIVOT[card]
                        self.assertEqual(x[i] + a*(x[(i+1) % n] - x[i]),
                                         b + displacements[i])
                    endpoints[setting] = x
                required = set()
                for i, (mid, gain) in enumerate(profile(word)):
                    for direction in (-1, 1):
                        bound = mid + direction * gain / 10
                        extreme = max(direction * x[i] for x in endpoints.values())
                        self.assertEqual(extreme, direction * bound)
                        witnesses = [s for s, x in endpoints.items() if x[i] == bound]
                        self.assertEqual(len(witnesses), 1)
                        required.update(witnesses)
                turns = list(sweep(word))
                self.assertEqual(set(turns), required)
                odd = word.count("R") % 2
                self.assertEqual(len(turns), 2*n if odd else 2)
                if odd:
                    for j, now in enumerate(turns):
                        after = turns[(j+1) % len(turns)]
                        changed = [i for i in range(n) if now[i] != after[i]]
                        self.assertEqual(changed, [j % n])

    def test_double_inventory(self):
        trials = [(limit(profile(w)), w) for w in orders(KIT * 2)]
        self.assertEqual(len(trials), 1160)
        self.assertEqual([w for e, w in trials if e >= best(2)], [KIT * 2])
        self.assertLess(best(2), best(3))
        self.assertLess(best(3), best(1))
        for copies in (1, 2, 3, 4, 5, 31, 100):
            self.assertEqual(limit(profile(KIT * copies)), best(copies))

    def test_short_obstructions(self):
        effective = best(2)
        for block in ("LR", "LLL", "RRRRLL"):
            self.assertTrue(forbidden(block, effective))
        for j in range(6):
            self.assertFalse(forbidden((KIT * 4)[j:j+18], effective))
        for w in orders(KIT * 2):
            if w != KIT * 2:
                self.assertTrue(any(b in w+w for b in ("LR", "LLL", "RRRRLL")))

    def test_fresh_commands(self):
        for start in (0, 1):
            x = Q(start)
            for card, direction in zip(KIT*2, "+++-+-" "---+-+", strict=True):
                a, b = PIVOT[card]
                d = best(1) if direction == "+" else -best(1)
                x = x + (b + d - x) / a
            self.assertEqual(x, Q(start + 4137, 4096))

    def test_closed_boundary_and_correlated_controls(self):
        self.assertEqual(radius(profile(KIT), best(1)), Q(1, 2))
        self.assertGreater(radius(profile(KIT * 2), best(1)), Q(1, 2))
        # Lock matching sleeves across the two kits. This recovers the
        # single-ring stroke, unlike the independent twelve-sleeve test.
        for signs in product((-1, 1), repeat=6):
            d = [a * best(1) for a in signs]
            x = pose(KIT, d)
            self.assertTrue(all(0 <= v <= 1 for v in x))
            self.assertEqual(pose(KIT * 2, d * 2), x * 2)

    def test_bad_inputs(self):
        for word in ("", "LHX"):
            with self.assertRaises(ValueError):
                profile(word)
        with self.assertRaises(ValueError):
            pose(KIT, [0])
        with self.assertRaises(ValueError):
            best(0)


if __name__ == "__main__":
    unittest.main()
