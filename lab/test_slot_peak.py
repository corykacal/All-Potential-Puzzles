"""Check the peak formula, dual certificates and binary extremizers."""
from collections import Counter
from itertools import combinations, product
import unittest

if __package__:
    from . import slot_peak as sp
else:
    import slot_peak as sp


def words(k, h):
    for n in range(h+1):
        yield from product(range(k), repeat=n)


def size(p, h):
    return sum(p.minimum(h).values())


class PeakTests(unittest.TestCase):
    def audit(self, machine, h):
        policy = sp.decoder(machine, h)
        recovered = Counter(machine.read(w) for w in words(len(machine.rows), h)
                            if sp.survives(machine, policy, w))
        self.assertEqual(recovered, machine.minimum(h))
        return sum(recovered.values())

    def test_small_binary(self):
        for colors in product(range(2), repeat=7):
            m = sp.tree(2, 2, dict(enumerate(colors[1:], 1)), colors[0])
            self.assertLessEqual(self.audit(m, 2), 5)

    def test_construction(self):
        for k in range(2, 6):
            for h in range(6):
                table = sp.hardest(k, h)
                self.assertEqual(self.audit(table, h), sp.peak(k, h))
                device = table.compile(h)
                self.assertEqual(len(device.colors), sp.peak(k, h))
                for w in words(k, h):
                    self.assertEqual(table.read(w), device.read(w))

    def test_borders(self):
        for h, expected in enumerate([11, 21, 39, 78, 151], 4):
            total = 0
            for bits in product(range(2), repeat=h):
                result = size(sp.exceptional(bits), h) == sp.peak(2, h)
                self.assertEqual(result, sp.border_ok(bits, 0), bits)
                colors = (0,) + tuple(1-a for a in bits)
                self.assertEqual(result, sp.marked_ok(2, bits, colors), bits)
                total += result
            self.assertEqual(total, expected)

    def test_four_press_exception(self):
        # Normalize the first decision and root, then at most 4 defects remain.
        hist = Counter()
        for d in range(5):
            for v in combinations(range(1, 31), d):
                p = sp.tree(2, 4, {x: x % 2 for x in v})
                m = size(p, 4)
                self.assertLessEqual(m, 26)
                if m == 26:
                    path = (d == 4 and v[0] <= 2 and
                            all((b-1)//2 == a for a, b in zip(v, v[1:])))
                    hist[d, path] += 1
        self.assertEqual(hist, {(2, False): 16, (4, False): 16, (4, True): 11})

    def test_colored_paths(self):
        for k, h in [(3, 4), (4, 3)]:
            count = 0
            for w in product(range(k), repeat=h):
                for shifts in product(range(1, k), repeat=h):
                    colors = (0,) + tuple((a+b) % k for a, b in zip(w, shifts))
                    node = 0
                    changes = {}
                    for a, b in zip(w, colors[1:]):
                        node = k*node+1+a
                        changes[node] = b
                    predicted = sp.marked_ok(k, w, colors)
                    self.assertEqual(predicted, size(sp.tree(k, h, changes), h) == sp.peak(k, h))
                    count += predicted
            self.assertEqual(count, {3: 1146, 4: 1668}[k])
        with self.assertRaises(ValueError):
            sp.marked_ok(3, (0, 2), (0, 1, 2))

    def test_boundary(self):
        self.assertEqual(sp.peak(2, 100), 2**101-102)
        for k, h in [(0, 1), (1, 3), (3.0, 2), (2, -1)]:
            with self.assertRaises(ValueError):
                sp.peak(k, h)
        with self.assertRaises(ValueError):
            sp.tree(2, 3, {15: 1})
        with self.assertRaises(ValueError):
            sp.exceptional((0, 2))
        self.assertFalse(sp.survives(sp.tree(2, 0), (), (0,)))


if __name__ == "__main__":
    unittest.main()
