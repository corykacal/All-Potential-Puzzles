import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import swapped_blocks as s


def after(f, g):
    """Apply g first."""
    return tuple(f[i] for i in g)


def undo(f):
    out = [0]*len(f)
    for i, j in enumerate(f):
        out[j] = i
    return tuple(out)


def scan(x, y, lengths):
    """X^t Y^t (XY)^(-t) by repeated multiplication."""
    same = tuple(range(len(x)))
    a = b = c = same
    z, out = undo(after(x, y)), {}
    for t in range(max(lengths)+1):
        if t in lengths:
            out[t] = after(after(a, b), c)
        a, b, c = after(a, x), after(b, y), after(c, z)
    return out


CASES = [(7, 2, 3), (5, 2, 4), (7, 3, 6), (3, 2, 4), (3, 2, 2), (13, 3, 3), (9, 8, 2),
         (11, 3, 5), (3, 2, 8), (5, 2, 8), (1, 0, 5), (15, 14, 2), (7, 2, 9), (11, 2, 10)]


class SwappedBlocks(unittest.TestCase):
    def test_presentations(self):
        for m, r, n in CASES:
            with self.subTest(m=m, r=r, n=n):
                x, y = map(tuple, s.controls(m, r, n))
                self.assertEqual(sorted(x), list(range(len(x))))
                self.assertEqual(sorted(y), list(range(len(y))))
                table = scan(x, y, {2*j for j in range(m*n)})
                answers = set(table.values())
                self.assertEqual(len(answers), m*n)
                same = tuple(range(len(x)))
                a = table[s.address(m, n, 1, 0)]
                b = table[s.address(m, n, 0, 1)]
                def power(g, k):
                    h = same
                    for _ in range(k):
                        h = after(h, g)
                    return h
                self.assertEqual(power(a, m), same)
                self.assertEqual(power(b, n), same)
                self.assertEqual(after(after(b, a), undo(b)), power(a, r))
                # every answer is the requested normal form, so products agree as well
                for u in range(m):
                    for v in range(n):
                        t = s.address(m, n, u, v)
                        self.assertEqual(table[t], after(power(a, u), power(b, v)))

    def test_products_directly(self):
        for m, r, n in [(7, 2, 3), (5, 2, 4), (3, 2, 4)]:
            x, y = map(tuple, s.controls(m, r, n))
            answers = set(scan(x, y, {2*j for j in range(m*n)}).values())
            self.assertTrue(all(after(f, g) in answers for f in answers for g in answers))

    def test_fourteen_slots_by_hand(self):
        x = (8, 9, 10, 11, 12, 13, 7, 1, 2, 3, 4, 5, 6, 0)
        y = (13, 10, 7, 11, 8, 12, 9, 5, 0, 2, 4, 6, 1, 3)
        for t, f in scan(x, y, set(range(0, 42, 2))).items():
            for p in range(7):
                self.assertEqual(f[p], (pow(2, t, 7)*p-t) % 7)

    def test_sizes(self):
        self.assertEqual(len(s.controls(7, 2, 3)[0]), 14)
        self.assertEqual(len(s.controls(5, 2, 4)[0]), 50)
        self.assertEqual(len(s.controls(7, 3, 6)[0]), 98)

    def test_rejects(self):
        for bad in [(4, 3, 2), (9, 4, 3), (7, 2, 2)]:
            with self.assertRaises(ValueError):
                s.controls(*bad)


if __name__ == "__main__":
    unittest.main()
