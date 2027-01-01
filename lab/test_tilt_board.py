"""Exact cell-level checks of the sparse permutation compiler."""
from itertools import permutations, product
import unittest

if __package__:
    from .tilt_board import CODES, binary, direct, first_returns, port, tilt, trace, tray
else:
    from tilt_board import CODES, binary, direct, first_returns, port, tilt, trace, tray


class TestTilt(unittest.TestCase):
    def test_all_pairs(self):
        for n in range(1, 5):
            ports = set(map(port, range(n)))
            for f, g in product(permutations(range(n)), repeat=2):
                cells = tray(f, g)
                for i in range(n):
                    self.assertEqual(first_returns(cells, port(i), ports),
                                     {port(i), port(f[i]), port(g[i])})
                    for action, table in zip(CODES, (f, g)):
                        p = port(i)
                        for sign in action:
                            p = tilt(cells, p, sign)
                        self.assertEqual(p, port(table[i]))

    def test_cost_and_count(self):
        examples = [((1, 0), (0, 1)),
                    ((1, 2, 0), (2, 1, 0)),
                    ((1, 3, 0, 2), (0, 3, 2, 1))]
        for tables in product(examples, repeat=2):
            boards = [tray(*g) for g in tables]
            for start in product(*(range(len(f)) for f, _ in tables)):
                abstract = binary(tables, start)
                raw = direct(boards, tuple(map(port, start)))
                for v, (d, count, _) in abstract.items():
                    end = tuple(map(port, v))
                    self.assertEqual(raw[end][:2], (4*d, count))
                    self.assertEqual(''.join(trace(raw, end)),
                                     ''.join(CODES[i] for i in trace(abstract, v)))

    def test_impossible(self):
        with self.assertRaises(ValueError):
            tray((1, 1), (1, 0))
        with self.assertRaises(ValueError):
            tray((), ())
        with self.assertRaises(ValueError):
            tilt(tray((0,), (0,)), (43, 43), 'L')


if __name__ == '__main__':
    unittest.main()
