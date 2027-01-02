"""Checks of research/bars/one_plate.md.

The machines without removable posts are scanned completely for two to four states and several numbers of bars. For more
states their rules are compared, copy by copy, with the machine of a single puzzle.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
import random
import unittest

if __package__:
    from . import weave_board as wb
    from .test_relay_bars import plays, realizes, steps
else:
    import weave_board as wb
    from test_relay_bars import plays, realizes, steps

# Ten cities. Every puzzle with five states is hidden among them
TEN = '01 02 03 04 12 13 14 18 23 24 26 27 29 34 36 46 47 48 69 79 89'.split()


class NothingToSet(unittest.TestCase):
    def scan(self, n, m, shown):
        """The legal poses fall into closed parts, one for each set of moves, and each part is its puzzle."""
        part = {}
        for p in wb.poses(m):
            part.setdefault(shown(p), set()).add(p)
        pairs = list(combinations(range(n), 2))
        self.assertEqual(set(part), {frozenset(e for i, e in enumerate(pairs) if b >> i & 1) for b in range(1 << len(pairs))})
        where = {p: edges for edges, poses in part.items() for p in poses}
        for edges, poses in part.items():
            self.assertTrue(all(where.get(q, edges) == edges for p in poses for q in steps(p)))
            plays(self, poses, m.sign, n, edges, n < 4)

    def test_every_puzzle_once(self):
        for n in (2, 3, 4):
            m, shown = wb.plate(n)
            self.assertEqual(len(m.size), 2*n+1)
            self.scan(n, m, shown)

    def test_any_number_of_bars(self):
        for n, numbers in ((2, (3,)), (3, (3, 4, 5)), (4, (3, 5, 8))):
            for bars in numbers:
                m, shown = wb.vault(n, bars)
                self.assertEqual(len(m.size), bars)
                self.scan(n, m, shown)

    def test_three_bars_for_the_complete_puzzle(self):
        for n in range(2, 6):
            realizes(self, wb.avenues(n), n, list(combinations(range(n), 2)))

    def test_sizes(self):
        for n in range(3, 11):
            m, _ = wb.plate(n)
            g, pairs = (n+2)//4, n*(n-1)//2
            self.assertEqual(max(m.size), 6*2**g-1)
            self.assertGreaterEqual(max(m.size)**(2*n+1), 2**pairs)
            self.assertLessEqual(g, Fraction(7, 8)+Fraction(pairs, 2*n+1))
            self.assertEqual(sorted(tuple(sorted(a)) for a in wb.turns(n)), list(combinations(range(n), 2)))
        for n in range(2, 7):
            pairs = n*(n-1)//2
            for bars in range(3, pairs+3):
                if pairs/bars <= 3:
                    m, _ = wb.vault(n, bars)
                    self.assertEqual(len(m.size), bars)
                    self.assertTrue(max(m.size) <= 2*n*n*2**-(-pairs//bars))
                    self.assertGreaterEqual(max(m.size)**bars, 2**pairs)

    def test_larger_machines_by_rules(self):
        """Up to eight states. Fix a copy of every bar. What remains is the machine of the puzzle that the copies name."""
        rng = random.Random(5)
        for n in range(5, 9):
            m, shown = wb.plate(n)
            cuts = range(3, 3*n-1, 3)

            def alone(edges):
                arcs = [a for a in wb.turns(n) if tuple(sorted(a)) in edges]
                return wb.relay(wb.relay(wb.rulers(n, arcs), 1, cuts), 0, cuts)
            base = alone(()).size
            for _ in range(5):
                start = [rng.randrange((s+1)//(b+1))*(b+1) for s, b in zip(m.size, base)]
                single = alone(shown(start))
                for (i, j), bad in m.no.items():
                    part = {(x-start[i], y-start[j]) for x, y in bad if 0 <= x-start[i] < base[i] and 0 <= y-start[j] < base[j]}
                    self.assertEqual(part, single.no[i, j])
            for b, (size, one) in enumerate(zip(m.size, base)):
                for x in range(one, size, one+1):               # a closed place
                    self.assertTrue(any(all(((x, y) if b < j else (y, x)) in m.no.get((min(b, j), max(b, j)), ())
                                            for y in range(m.size[j])) for j in range(len(m.size)) if j != b))


class Kit(unittest.TestCase):
    def test_posts_and_clearance(self):
        """Square posts and a square pin of 4.5 mm on a 6 mm grid. Lanes stay free, a post always blocks its point."""
        for n, span, posts in ((6, 96, 15), (8, 132, 28)):
            pitch, side = Fraction(6), Fraction(9, 2)
            m = wb.rulers(n, [])
            self.assertEqual((m.size[0]-1)*pitch, span)
            self.assertEqual(sum(i < j for i, j in product(range(n), repeat=2)), posts)
            self.assertEqual(len(m.no[0, 1]), 2*posts)
            reach = side                                        # half a pin and half a post
            self.assertTrue(pitch/2 < reach <= pitch)
            marks = [(3*i+1)*pitch for i in range(n)]
            lanes = [3*i*pitch for i in range(n)]
            # a pin that runs in a lane, off by at most 1.5 mm, misses every post
            self.assertTrue(all(abs(l+e-k) >= reach for l in lanes for k in marks for e in (Fraction(-3, 2), Fraction(3, 2))))
            self.assertTrue(all(b-a-side > side for a, b in zip(marks, marks[1:])))

    def test_six_states_on_the_kit(self):
        """Three houses and three wells, set as in the note."""
        wells = [(i, j) for i in (0, 1, 2) for j in (3, 4, 5)]
        m = wb.rulers(6, wells)
        above = {(x//3, y//3) for x, y in m.no[0, 1] if x < y}
        self.assertEqual(above, {(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)})
        realizes(self, m, 6, wells)


class TenCities(unittest.TestCase):
    def test_every_five(self):
        edges = {frozenset(map(int, e)) for e in TEN}
        self.assertEqual(len(edges), 21)
        seen, rings, lone, full = set(), [], [], []
        pairs = list(combinations(range(5), 2))
        turns = list(permutations(range(5)))
        for five in combinations(range(10), 5):
            bits = [frozenset((five[a], five[b])) in edges for a, b in pairs]
            if sum(bits) == 5 and all(sum(b for b, e in zip(bits, pairs) if v in e) == 2 for v in range(5)):
                rings.append(five)
            lone += [five]*(not any(bits))
            full += [five]*all(bits)
            if tuple(bits) not in seen:
                table = dict(zip(pairs, bits))
                seen.update(tuple(table[tuple(sorted((g[a], g[b])))] for a, b in pairs) for g in turns)
        self.assertEqual(len(seen), 2**10)
        self.assertEqual((rings, lone, full), ([(1, 3, 6, 8, 9)], [(0, 5, 6, 7, 8)], [(0, 1, 2, 3, 4)]))
        self.assertEqual(wb.rulers(10, [tuple(sorted(e)) for e in edges]).size, (29, 29, 3))


if __name__ == '__main__':
    unittest.main()
