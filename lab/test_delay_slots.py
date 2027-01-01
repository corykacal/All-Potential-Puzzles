"""Brute force every binary permutation machine on at most five positions."""
from collections import Counter
from itertools import product, permutations
import unittest

if __package__:
    from .delay_slots import Rule, from_wins, plan
else:
    from delay_slots import Rule, from_wins, plan


def outcomes(n, a, b):
    """Return all single-target truth tables through length 3 from start zero."""
    codes = [0]*n
    states = [0]
    for i in range(7):
        q = states[i]
        states.extend((a[q], b[q]))
    for j, q in enumerate(states):
        codes[q] |= 1 << j
    return codes


class Cutoff(unittest.TestCase):
    def test_all_tables(self):
        seen = {}
        for n in range(1, 6):
            for a, b in product(permutations(range(n)), repeat=2):
                for code in outcomes(n, a, b):
                    seen.setdefault(code, n)
        words = [w for k in range(4) for w in product('ab', repeat=k)]
        census = Counter()
        for bits in range(1 << len(words)):
            wins = [w for i, w in enumerate(words) if bits >> i & 1]
            try:
                r = from_wins(wins, 'ab', 3).machine
            except ValueError as err:
                self.assertIn('Folding forces', str(err))
                self.assertNotIn(bits, seen)
                census[0] += 1
                continue
            self.assertEqual(seen.get(bits, 6), r.n)
            self.assertEqual(outcomes(r.n, r.rows['a'], r.rows['b'])[r.goal], bits)
            census[r.n] += 1
        self.assertEqual(census, {0: 32305, 1: 1, 2: 7, 3: 39, 4: 162, 5: 192, 6: 62})

    def test_alternating_limits(self):
        d = from_wins(['a', 'bc'], 'abc', 2)
        self.assertEqual(d.layers, (1, 1))
        self.assertEqual(d.tight, ('c', 'b'))
        self.assertEqual(d.machine.n, 5)
        for n in range(2, 16):
            rule = from_wins(['a', 'bc'], 'abc', n).machine
            self.assertEqual(rule.n, 2*n+1)
            if n <= 6:
                wins = [''.join(w) for i in range(n+1) for w in product('abc', repeat=i)
                        if rule.accepts(w)]
                self.assertEqual(wins, ['a', 'bc'])

    def test_edges(self):
        self.assertEqual(from_wins([''], 'ab', 0).machine.n, 1)
        self.assertEqual(from_wins([], 'ab', 0).machine.n, 2)
        self.assertEqual(from_wins(['', 'a', 'aa'], 'a', 2).machine.n, 1)
        with self.assertRaises(ValueError):
            plan(Rule(2, {'a': (1, None)}, 0, 1), 0)
        with self.assertRaises(ValueError):
            from_wins(['b'], 'a', 2)
        with self.assertRaises(ValueError):
            plan(Rule(2, {'a': (0, 1)}, 0, 0), 3)


if __name__ == '__main__':
    unittest.main()
