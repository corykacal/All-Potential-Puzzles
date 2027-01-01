"""Independent structural checks against optimal folding of explicit balls."""
import unittest
from itertools import product

if __package__:
    from . import flip_peak as fp
    from .flip_colors import compile_ball
else:
    import flip_peak as fp
    from flip_colors import compile_ball


def line(n):
    h = n//2
    return [tuple((int(i > 0)+j) % 2 for j in range(abs(i))) for i in range(-h, h+1)]


def reduced(k, h):
    layer = [()]
    yield ()
    for _ in range(h):
        layer = [w+(a,) for w in layer for a in range(k) if not w or a != w[-1]]
        yield from layer


class PeakTests(unittest.TestCase):
    def test_explicit_rules(self):
        for k in range(2, 6):
            fixed = fp.persistent(k)
            for h in range(7):
                rule = fp.hardest(k, h)
                device = fp.through(rule, h)
                self.assertEqual(len(device.colors), fp.peak(k, h))
                for row in device.rows.values():
                    self.assertEqual(tuple(row[i] for i in row), tuple(range(len(row))))
                seen = 0
                for w in reduced(k, h):
                    normal = w[-1] if w else 0
                    if w == ((1, 0) if k == 2 else (2,)):
                        normal = 1
                    self.assertEqual(fixed.read(w), normal)
                    self.assertEqual(device.read(w), rule.read(w))
                    seen += 1
                self.assertEqual(seen, fp.ball(k, h))

    def test_every_small_binary_line(self):
        representatives = {'010001101', '010110001'}
        nine = set()
        for h, count in enumerate([2, 0, 0, 0, 8, 48]):
            words = line(2*h+1)
            best = full = 0
            for colors in product('01', repeat=len(words)):
                slots = len(compile_ball((0, 1), dict(zip(words, colors))).colors)
                best = max(best, slots)
                self.assertEqual(fp.line_full(colors), slots == len(words))
                if slots == len(words):
                    full += 1
                    if h == 4:
                        nine.add(''.join(colors))
            self.assertEqual(best, fp.peak(2, h))
            self.assertEqual(full, count)
        self.assertEqual(nine, {t for w in representatives for s in (w, w[::-1])
                                for t in (s, s.translate(str.maketrans('01', '10')))})

    def test_all_ternary_tables_through_two(self):
        words = list(reduced(3, 2))
        count = 0
        for other in product(range(3), repeat=len(words)-1):
            table = dict(zip(words, (0,)+other))
            size = len(compile_ball(range(3), table).colors)
            self.assertLessEqual(size, 9)
            count += size == 9
        self.assertEqual(count, 72)

    def test_radius_three_classification(self):
        for k in range(2, 6):
            count = 0
            for f in product(range(k), repeat=k):
                slots = len(fp.through(fp.first_layer(f), 3).colors)
                self.assertEqual(fp.full_three(f), slots == fp.ball(k, 3), f)
                count += fp.full_three(f)
            self.assertEqual(count, k**(k-1)-k)

    def test_invalid(self):
        for k, h in [(1, 2), (2, -1), (3.5, 0), (3, True)]:
            with self.assertRaises(ValueError):
                fp.peak(k, h)
        with self.assertRaises(ValueError):
            fp.line_full('10')
        with self.assertRaises(ValueError):
            fp.full_three([3, 2, 1])
        with self.assertRaises(ValueError):
            fp.first_layer([1, 0], root=3)


if __name__ == '__main__':
    unittest.main()
