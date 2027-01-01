"""Verify the slot puzzles both as direct permutations and as prefix words."""
from itertools import product
import unittest

if __package__:
    from . import fixed_v as v, pass_steps as p
else:
    import fixed_v as v
    import pass_steps as p


class Steps(unittest.TestCase):
    def test_four_levels(self):
        panel = v.apparatus()
        for n in range(7):
            for letters in product('ab', repeat=n):
                point = 0
                for x in letters:
                    point = (1, 0, 2)[point] if x == 'a' else (point-1) % 3
                results = [n % 2 == 0, point == 0, n % 3 != 2, n % 4 != 3]
                for k, home in enumerate(results, start=1):
                    moves = p.route(k, ''.join(letters))
                    dest = p.replay(moves)
                    self.assertEqual(dest == p.HOME, home)
                    self.assertEqual(p.replay(moves*2), p.HOME)
                    w = p.loop(moves)
                    self.assertEqual(v.contracts(panel, (), w), home)
                    self.assertEqual(v.table(w), v.table(v.permutation(list(map(int, dest)))))

    def test_shortcuts(self):
        self.assertEqual(p.discover(), p.FOUR)
        self.assertEqual(p.replay(p.route(2, 'ab')), p.HOME)
        self.assertNotEqual(p.replay(p.route(2, 'ba')), p.HOME)
        for n in range(24):
            self.assertEqual(p.replay(p.route(3, 'a'*n)), '3210' if n%3 == 2 else p.HOME)
            self.assertEqual(p.replay(p.route(4, 'a'*n)), '1032' if n%4 == 3 else p.HOME)
        for level, word in ((0, ''), (True, 'a'), (5, ''), (2, 'c')):
            with self.assertRaises(ValueError):
                p.route(level, word)


if __name__ == '__main__':
    unittest.main()
