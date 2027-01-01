"""Exhaustive independent checks of finite-horizon permutation covers."""
from collections import Counter
from itertools import permutations, product
from math import comb
import unittest

if __package__:
    from . import delay_colors as dc
    from .delay_slots import from_wins
else:
    import delay_colors as dc
    from delay_slots import from_wins


def words(alphabet, horizon):
    for n in range(horizon+1):
        yield from product(alphabet, repeat=n)


def brute():
    """Enumerate every labeled machine on up to five slots with initial slot 0."""
    profiles = [set() for _ in range(128)]
    checked = 0
    for size in range(1, 6):
        for a, b in product(permutations(range(size)), repeat=2):
            # Words in order: empty, a, b, aa, ab, ba, bb.
            slots = (0, a[0], b[0], a[a[0]], b[a[0]], a[b[0]], b[b[0]])
            patterns = [0]
            for i in range(size):
                mark = sum(1 << j for j, q in enumerate(slots) if i == q)
                patterns += [pattern | mark for pattern in patterns]
            for mask, pattern in enumerate(patterns):
                profiles[pattern].add((size-mask.bit_count(), mask.bit_count()))
                checked += 1
    return checked, profiles


class ColorTests(unittest.TestCase):
    def replay(self, spec, horizon, expected):
        self.assertEqual(spec.minimum(horizon), expected)
        device = spec.compile(horizon)
        self.assertEqual(Counter(device.colors), expected)
        for row in device.rows.values():
            self.assertEqual(sorted(row), list(range(len(device.colors))))
        for w in words(spec.rows, horizon):
            self.assertEqual(spec.read(w), device.read(w), w)
        return device

    def test_all_binary_tables(self):
        checked, profiles = brute()
        self.assertEqual(checked, 470322)
        hist = Counter()
        inputs = tuple(words('ab', 2))
        for mask, attainable in enumerate(profiles):
            red, green = (min(values) for values in zip(*attainable))
            self.assertIn((red, green), attainable)
            hist[red+green] += 1
            table = tuple(bool(mask & (1 << j)) for j in range(7))
            spec = dc.Machine(table, {'a': (1,3,5,0,0,0,0), 'b': (2,4,6,0,0,0,0)})
            self.replay(spec, 2, {i: n for i, n in enumerate((red, green)) if n})
            yes = [w for w, y in zip(inputs, table) if y]
            if green > 1:
                with self.assertRaises(ValueError):
                    from_wins(yes, 'ab', 2)
            else:
                one = from_wins(yes, 'ab', 2)
                self.assertEqual(one.machine.n, red+1)
        self.assertEqual(hist, {1: 2, 2: 6, 3: 48, 4: 52, 5: 20})

    def test_horizon_three(self):
        rows = {a: tuple(2*q+1+i if q < 7 else 0 for q in range(15))
                for i, a in enumerate('ab')}
        all_goals, one_goal = Counter(), Counter()
        for mask in range(1 << 15):
            spec = dc.Machine(tuple(bool(mask >> q & 1) for q in range(15)), rows)
            counts = spec.minimum(3)
            all_goals[sum(counts.values())] += 1
            one_goal[0 if counts.get(True, 0) > 1 else counts.get(False, 0)+1] += 1
        self.assertEqual(all_goals, dict(enumerate(
            (2, 6, 78, 618, 2668, 7180, 10188, 7688, 3200, 948, 176, 16), 1)))
        # Independent positive-path folding census in test_delay_slots.py.
        self.assertEqual(one_goal, {0: 32305, 1: 1, 2: 7, 3: 39, 4: 162, 5: 192, 6: 62})

    def test_patterns(self):
        for d in range(1, 7):
            for pattern in product('ab', repeat=d):
                p = dc.subsequence(pattern, 'ab')
                runs = 1+sum(x != y for x, y in zip(pattern, pattern[1:]))
                self.assertEqual(p.degree(), runs)
                for h in range(10):
                    expected = dc.run_counts(pattern, h)
                    self.assertEqual(p.minimum(h), expected)
                    if h == 6:
                        self.replay(p, h, expected)
        self.assertEqual(sum(dc.run_counts('aba', 1000).values()), comb(1001, 3))

    def test_full_memory(self):
        p = dc.ending()
        self.assertIsNone(p.degree())
        for h in range(1, 10):
            self.replay(p, h, {'red': 2**(h-1), 'green': 2**(h-1)})
        self.assertEqual(sum(p.minimum(512).values()), 2**512)

    def test_outputs(self):
        # A four-state pattern tracker with an intermediate progress color.
        p = dc.Machine(('cold', 'cold', 'warm', 'hot'),
                       {'a': (1,1,3,3), 'b': (0,2,2,3)})
        for h in range(6):
            self.replay(p, h, p.minimum(h))
        self.replay(dc.Machine(('a', 'b'), {}, 1), 7, {'b': 1})
        self.replay(dc.Machine((0, 1), {'x': (1, 1)}, 1), 0, {1: 1})
        self.assertEqual(dc.Machine((0, 1), {'x': (1, 1)}, 1).degree(), 0)
        self.assertEqual(dc.Machine((0, 0), {'x': (1, 1), 'y': (0, 0)}).degree(), 0)
        self.assertEqual(dc.Machine((0, 1), {'x': (1, 0)}).degree(), 0)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            dc.Machine((1,), {'a': (1,)})
        with self.assertRaises(ValueError):
            dc.Machine((1,), {'a': (0, 0)})
        with self.assertRaises(ValueError):
            dc.ending().compile(-1)
        with self.assertRaises(ValueError):
            dc.subsequence('ba', 'a')
        with self.assertRaises(ValueError):
            dc.run_counts('', 2)


if __name__ == '__main__':
    unittest.main()
