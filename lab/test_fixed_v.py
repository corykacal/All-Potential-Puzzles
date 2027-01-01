"""Independent finite leaf actions and presentation checks."""
from fractions import Fraction
from itertools import permutations, product
import unittest

if __package__:
    from . import fixed_v as v
    from .test_universal_panel import read_relations
else:
    import fixed_v as v
    from test_universal_panel import read_relations


def cyclic(n):
    return [[(x+y) % n for y in range(n)] for x in range(n)]


def symmetric_three():
    p = list(permutations(range(3)))
    return [[p.index(tuple(y[i] for i in x)) for y in p] for x in p]


class FixedV(unittest.TestCase):
    def test_relations(self):
        for r in v.presentation():
            self.assertEqual(v.table(r), (('', ''),))
        self.assertNotEqual(v.table((1, 2, -1, -2)), (('', ''),))
        self.assertEqual(len(v.top_words()), 24)
        self.assertEqual(max(map(len, v.top_words().values())), 6)
        for linear, digits, margin in [(False, 9, 2**281-3), (True, 11, 595)]:
            kit = v.apparatus(linear=linear).kits[()]
            self.assertEqual((kit.model.n, len(kit.caps)), (1168, digits))
            self.assertEqual(read_relations(kit), list(v.presentation()))
            self.assertEqual(min(kit.radius), Fraction(1, margin))

    def test_permutation(self):
        for n in range(1, 7):
            for p in permutations(range(n)):
                w = v.permutation(p)
                k = max(2, (n-1).bit_length())
                def bits(i):
                    return format(i, f'0{k}b')
                expected = v.reduce_table((bits(i), bits(p[i] if i < n else i))
                                          for i in range(1 << k))
                self.assertEqual(v.table(w), expected)
        self.assertEqual(v.table(v.swap('010', '10011')),
                         v.table(v.swap('10011', '010')))
        with self.assertRaises(ValueError):
            v.swap('010', '01')
        with self.assertRaises(ValueError):
            v.permutation([1, 1])

    def test_upgrade(self):
        small = cyclic(3)
        large = symmetric_three()
        inclusion = (0, 3, 4)
        upgraded = v.upgrade(small, large, inclusion)
        words = v.regular_words(large, upgraded)
        for old, new in zip(v.regular_words(small), inclusion):
            self.assertEqual(v.table(old), v.table(words[new]))
        for n in range(1, 16):
            v.check_code(v.full_code(n), n)
        with self.assertRaises(ValueError):
            v.upgrade(small, large, (0, 0, 0))
        with self.assertRaises(ValueError):
            v.regular_words(small, ("00", "01", "11"))

    def test_quotient(self):
        s, t = (0,), (1,)
        panel = v.apparatus([s, t], linear=True)
        groups = {s: symmetric_three(), t: cyclic(2)}
        sign = (0, 1, 1, 0, 0, 1)
        marked = v.embed(panel, groups, {(s, t): sign})
        self.assertIs(panel.kits[s].model, panel.kits[t].model)
        for q, mul in groups.items():
            words = marked[q]
            self.assertEqual(len({tuple(v.project(panel, q, w).items()) for w in words}), len(mul))
            for i, j in product(range(len(mul)), repeat=2):
                self.assertTrue(v.contracts(panel, q, words[i]+words[j]+v.inverse(words[mul[i][j]])))
        for i, j in enumerate(sign):
            self.assertTrue(v.contracts(panel, t, marked[s][i]+v.inverse(marked[t][j])))
        self.assertFalse(v.contracts(panel, s, marked[s][3]))
        self.assertTrue(v.contracts(panel, t, marked[s][3]))
        with self.assertRaises(ValueError):
            v.embed(panel, groups, {(s, t): (1,)*6})
        with self.assertRaises(ValueError):
            v.regular_words([[0, 1], [0, 1]])
        with self.assertRaises(ValueError):
            v.contracts(panel, t, [7])


if __name__ == '__main__':
    unittest.main()
