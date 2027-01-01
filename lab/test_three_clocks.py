"""Physical-cell checks and inverse design tests for Three Clocks."""
from itertools import combinations, product
from math import prod
import unittest

if __package__:
    from .three_clocks import closest_max_gap, distance, pad, profile, search, strip, tables
    from .tilt_board import CODES, direct, first_returns, tilt, trace
else:
    from three_clocks import closest_max_gap, distance, pad, profile, search, strip, tables
    from tilt_board import CODES, direct, first_returns, tilt, trace


class ThreeClocks(unittest.TestCase):
    def test_all_commands(self):
        for n in range(3, 36, 2):
            cells = strip(n)
            self.assertEqual(len(cells), 47*n-7)
            self.assertEqual(max(x for x, y in cells), 10*n+8)
            self.assertEqual((min(y for x, y in cells), max(y for x, y in cells)), (-4, 6))
            ports = set(map(pad, range(n)))
            for i in range(n):
                expected = {pad(i)}
                for code, perm in zip(CODES, tables(n)):
                    p = pad(i)
                    for action in code:
                        p = tilt(cells, p, action)
                    self.assertEqual(p, pad(perm[i]))
                    expected.add(p)
                self.assertEqual(first_returns(cells, pad(i), ports), expected)

    def test_every_port_tuple_and_optimum(self):
        for m in (5, 7, 9):
            sizes = (m-2, m, m+2)
            trips = {}
            for k in range(1, 4):
                for group in combinations(range(3), k):
                    ns = tuple(sizes[i] for i in group)
                    paths = direct([strip(n) for n in ns], (pad(0),)*k)
                    trips[group] = lengths = {}
                    for g in product(*(range(n) for n in ns)):
                        end = tuple(map(pad, g))
                        d, count, _ = paths[end]
                        self.assertEqual((d, count), (4*distance(ns, g), 1))
                        lengths[g] = d//4
                    if k == 3 and m == 5:
                        self.assertEqual(len(paths), 840)
                        win = tuple(map(pad, (2, 1, 2)))
                        self.assertEqual(''.join(trace(paths, win)), 'URDLDRUL'*40+'URDL')

            # No modular arithmetic in the optimization oracle.
            costs = []
            for g, full in trips[0, 1, 2].items():
                worst = max(trips[p][tuple(g[i] for i in p)]
                            for p in combinations(range(3), 2))
                if all(g) and worst < full:
                    costs.append((worst, -full, g))
            expected = (2*m+1, 3-(m-1)*(m*m-4))
            self.assertEqual(min(costs)[:2], expected)
            self.assertEqual([g for w, f, g in costs if (w, f) == expected], [(2, 1, 2)])
            self.assertEqual(search(sizes), (2, 1, 2))

    def test_direct_formula(self):
        for m in range(5, 500, 2):
            sizes = (m-2, m, m+2)
            full, omitted = profile(sizes, (2, 1, 2))
            self.assertEqual(omitted, (2*m+1, 2, 2*m-2))
            self.assertEqual(full, (m-1)*(m*m-4)-3)
            self.assertEqual(full-max(omitted), prod(sizes)-m*(m+2))
            if m >= 7:
                self.assertEqual(closest_max_gap(sizes), (2*m+1, (2, 1, 2)))

    def test_gap_scan(self):
        for sizes in ((3, 5), (5, 7, 9), (7, 9, 11, 13), (11, 13, 17)):
            best = []
            bound = prod(sizes)-prod(sizes)//min(sizes)
            for g in product(*(range(1, n) for n in sizes)):
                f, partial = profile(sizes, g)
                self.assertLessEqual(f-max(partial), bound)
                if f-max(partial) == bound:
                    best.append((max(partial), g))
            self.assertEqual(closest_max_gap(sizes), min(best))
        self.assertEqual(closest_max_gap((9, 11, 13, 17)), (573, (5, 1, 1, 4)))

    def test_reject(self):
        for sizes in ((3, 7), (5, 5), (8, 9), (7,)):
            with self.assertRaises(ValueError):
                closest_max_gap(sizes)
        for sizes, goals in [((3, 9), (2, 1)), ((4,), (1,)), ((5,), (5,)), ((5,), ())]:
            with self.assertRaises(ValueError):
                distance(sizes, goals)


if __name__ == '__main__':
    unittest.main()
