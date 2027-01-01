"""Direct paths versus two opposing scans in V."""
from itertools import product
import unittest

if __package__:
    from . import fixed_v as v
    from .opposite import Rule, infer
else:
    import fixed_v as v
    from opposite import Rule, infer


class Opposite(unittest.TestCase):
    def test_fold(self):
        paths = ['ab', 'ad', 'cb']
        r = infer(paths)
        self.assertEqual(r.n, 3)
        self.assertTrue(r.accepts("cd"))
        with self.assertRaisesRegex(ValueError, 'forced'):
            infer(paths, ['cd'])
        self.assertFalse(infer([], ['']).accepts(()))
        self.assertEqual(infer(['', 'ab', 'b']).n, 1)
        with self.assertRaises(ValueError):
            Rule(2, {'a': (0, 0)}, 0, 1)

    def test_direction(self):
        r = Rule(3, {'x': (0, 2, 1), 'y': (0, 1, None), 'z': (1, 0, 2)}, 0, 0)
        probe = r.compile()
        for w, good in [('', True), ('x', True), ('y', True),
                        ('zyxxz', True), ('zxyxz', False)]:
            self.assertEqual(r.accepts(w), good)
            self.assertEqual(v.table(probe.word(w)) == (('', ''),), good)

    def test_all_one_letter_samples(self):
        for choices in product((False, True), repeat=5):
            r = infer(['a'*i for i, b in enumerate(choices) if b], alphabet='a')
            p = r.compile()
            for n in range(7):
                w = 'a'*n
                out = v.table(p.word(w))
                self.assertEqual(sum(i != j for i, j in out), 0 if r.accepts(w) else 4)
                d = dict(out)
                self.assertTrue(all(d.get(y) == x for x, y in out))


if __name__ == '__main__':
    unittest.main()
