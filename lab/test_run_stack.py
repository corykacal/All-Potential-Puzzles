"""Check exact equality in V against direct one-sided stack simulations."""
from itertools import product
import unittest

if __package__:
    from . import fixed_v as v
    from .run_marker import compile_dfa
    from .run_stack import certify, compile_stack, intersect
else:
    import fixed_v as v
    from run_marker import compile_dfa
    from run_stack import certify, compile_stack, intersect


def balanced(word, pairs):
    stack = []
    for c in word:
        if c in pairs:
            stack.append(pairs[c])
        elif c in pairs.values() and (not stack or stack.pop() != c):
            return False
    return not stack


class RunStack(unittest.TestCase):
    def check_probe(self, device, word, failures):
        probe = device.probe(iter(word))
        passes = 2 if device.returns else 4
        overhead = 2*len(device.marker) + (0 if device.returns else 2*len(device.guard))
        self.assertEqual(len(probe), passes*len(device.stream(word))+overhead)
        result = v.table(probe)
        self.assertEqual(result == (('', ''),), failures == 0, word)
        moved = {(x, y) for x, y in result if x != y}
        self.assertEqual(len(moved), 4*failures, word)
        self.assertEqual(moved, {(y, x) for x, y in moved}, word)
        for x, y in moved:
            self.assertEqual(x[:-1], y[:-1])

    def test_dyck(self):
        pairs = {'(': ')', '[': ']'}
        p = compile_stack(pairs, neutral='.')
        for s in ('', '.', '([])', '[.()]', '([)]', ')(', '(()', '[]])()'):
            self.check_probe(p, s, int(not balanced(s, pairs)))
        self.assertEqual(len(p.probe('([])')), len(p.probe('([)]')))
        self.assertEqual(p.probe('[]'), p.probe('[.]'))

    def test_one_pair(self):
        pairs = {'(': ')'}
        p = compile_stack(pairs)
        for n in range(6):
            for w in product('()', repeat=n):
                self.check_probe(p, w, int(not balanced(w, pairs)))

    def test_annotated_palindrome(self):
        pairs = {'a': 'A', 'b': 'B'}
        phase = compile_dfa(3, {'a': (0,2,2), 'b': (0,2,2),
                                'A': (1,1,2), 'B': (1,1,2)}, 0, {0,1})
        p = intersect(compile_stack(pairs), phase)
        self.assertFalse(p.returns)
        for w, failures in [('abBA', 0), ('abAB', 1), ('aAbB', 1), ('Ba', 2)]:
            self.check_probe(p, w, failures)

    def test_three_blocks(self):
        ab = compile_stack({'a': 'b'}, neutral='c')
        bc = compile_stack({'b': 'c'}, neutral='a')
        two = intersect(ab, bc)
        self.assertTrue(two.returns)
        for s, failures in [('abcabc', 0), ('aabbcc', 0), ('acb', 1), ('ca', 2)]:
            self.check_probe(two, s, failures)
        order = compile_dfa(4, {'a': (0,3,3,3), 'b': (1,1,3,3),
                                'c': (2,2,2,3)}, 0, {0,1,2})
        p = intersect(ab, bc, order)
        for s, failures in [('abc', 0), ('abcabc', 1), ('ca', 3)]:
            self.check_probe(p, s, failures)

    def test_trace(self):
        stack = compile_stack({'(': ')'})
        p = certify(stack, 2, {'(': (1,1), ')': (0,0)}, 0, {0})
        self.assertTrue(p.returns)
        self.check_probe(p, [(0,)], 0)
        self.check_probe(p, [('(',0), (')',1), (0,)], 0)
        self.check_probe(p, [('(',0), (')',0), (0,)], 1)
        self.check_probe(p, [('(',0), (1,)], 2)
        self.check_probe(p, [(')',0), (0,)], 1)

    def test_errors(self):
        for pairs in ({}, {'(': ')', '[': ')'}, {'a': 'a'}):
            with self.assertRaises(ValueError):
                compile_stack(pairs)
        with self.assertRaises(ValueError):
            compile_stack({'(': ')'}, neutral='(')
        with self.assertRaises(ValueError):
            intersect(compile_stack({'(': ')'}), compile_stack({'a': 'b'}))
        with self.assertRaises(ValueError):
            intersect()
        with self.assertRaises(KeyError):
            compile_stack({'(': ')'}).probe('a')


if __name__ == '__main__':
    unittest.main()
