"""Checks of research/bars/relay_bars.md.

A machine is scanned from its forbidden pairs. A pose is at a state when the fixed reading names one. The rest is cut
into corridors, and the graph with its parallel moves is rebuilt from the doors. Ranks over GF(2) check the shape.
"""
from collections import Counter
from itertools import combinations, product
import random
import unittest

if __package__:
    from . import weave_board as wb
    from .test_weave_board import cubes, graphs, parts
else:
    import weave_board as wb
    from test_weave_board import cubes, graphs, parts


def steps(p):
    return [p[:i]+(a+e,)+p[i+1:] for i, a in enumerate(p) for e in (-1, 1)]


def cells(poses):
    """All unit cubes with legal corners, as (lowest corner, axes), listed by dimension."""
    levels = [{(p, ()) for p in poses}]
    while levels[-1]:
        here = levels[-1]
        levels.append({(p, axes+(i,)) for p, axes in here for i in range(axes[-1]+1 if axes else 0, len(p))
                       if (p[:i]+(p[i]+1,)+p[i+1:], axes) in here})
    return levels[:-1]


def realizes(case, m, n, edges, shape=True):
    """All legal poses of a machine against one puzzle."""
    poses = set(wb.poses(m))
    for p in list(poses)[:50]:
        case.assertTrue(wb.legal(m, p))
    plays(case, poses, m.sign, n, edges, shape)


def plays(case, poses, sign, n, edges, shape=True):
    """Strict form: stations and corridors are connected, no step joins two stations, doors match the moves."""
    at = {p: sign(p) for p in poses}
    stations = [{p for p in poses if at[p] == v} for v in range(n)]
    for s in stations:
        case.assertEqual(len(parts(s, steps)), 1)
    found = Counter()
    for c in parts({p for p in poses if at[p] is None}, steps):
        doors = [at[q] for p in c for q in steps(p) if q in poses and at[q] is not None]
        case.assertEqual(len(doors), 2)
        found[tuple(sorted(doors))] += 1
    for p in poses:
        for q in steps(p):
            case.assertTrue(q not in poses or None in (at[p], at[q]) or at[p] == at[q])
    case.assertEqual(found, Counter(tuple(sorted(e)) for e in edges))
    if shape:
        whole = len(parts(range(n), lambda v: {b for e in edges for a, b in (e, e[::-1]) if a == v}))
        loops = len(edges)-n+whole
        case.assertEqual(cubes(poses), [whole, loops] if loops else [whole])
        for s in stations:
            case.assertEqual(cubes(s), [1])


def labelled(n):
    pairs = list(combinations(range(n), 2))
    return [[e for i, e in enumerate(pairs) if bits >> i & 1] for bits in range(1 << len(pairs))]


def longest(n, pieces):
    """Places of the longest piece when a ruler with 3n-1 places is cut into nearly equal pieces."""
    marks = [(3*n-1)*t//pieces for t in range(pieces+1)]
    return max(b-a+(t > 0)+(t < pieces-1) for t, (a, b) in enumerate(zip(marks, marks[1:])))


class Rulers(unittest.TestCase):
    def test_all_small_graphs(self):
        for n in range(1, 6):
            pairs = list(combinations(range(n), 2))
            for bits in range(1 << len(pairs)):
                if n == 5 and bits % 17:
                    continue
                edges = [e for i, e in enumerate(pairs) if bits >> i & 1]
                m = wb.rulers(n, edges)
                self.assertEqual(m.size, (3*n-1, 3*n-1, 3))
                realizes(self, m, n, edges, n < 5)

    def test_second_half_doubles(self):
        rng = random.Random(2)
        for _ in range(12):
            n = rng.randrange(2, 5)
            arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < .5]
            realizes(self, wb.rulers(n, arcs), n, arcs)

    def test_tight(self):
        for n in range(2, 6):
            for edges in labelled(n) if n < 5 else graphs(n):
                m = wb.tight(n, edges)
                self.assertEqual(sum(m.size), 4*n+7)
                realizes(self, m, n, edges)


class Relay(unittest.TestCase):
    def test_subdivision(self):
        """On random rules the new space is the old one with the handover steps cut in two."""
        rng, seen = random.Random(6), 0
        for _ in range(200):
            size = tuple(rng.randrange(1, 6) for _ in range(rng.randrange(1, 5)))
            no = {(i, j): {(a, b) for a in range(size[i]) for b in range(size[j]) if rng.random() < .25}
                  for i, j in combinations(range(len(size)), 2)}
            bar = max(range(len(size)), key=lambda i: size[i])
            m = wb.Machine(size, no, lambda p: p)
            if size[bar] < 2 or not wb.poses(m):
                continue
            seen += 1
            cuts = rng.sample(range(1, size[bar]), rng.randrange(1, size[bar]))
            new = wb.relay(m, bar, cuts)
            k = len(cuts)
            self.assertEqual(sum(new.size), sum(size)+2*k)
            old, fresh = cells(set(wb.poses(m))), cells(set(wb.poses(new)))
            crossing = [sum(bar in axes and p[bar]+1 in cuts for p, axes in level) for level in old]+[0]
            want = [len(level)+crossing[d]+crossing[d+1] for d, level in enumerate(old)]
            self.assertEqual([len(level) for level in fresh], want)
            self.assertEqual(cubes(wb.poses(m)), cubes(wb.poses(new)))
            self.assertEqual({new.sign(p) for p in wb.poses(new)}, set(wb.poses(m)))
        self.assertGreater(seen, 100)

    def test_every_number_of_bars(self):
        """From three bars to 6n-1 bars with three places. Every graph up to three states and a sample up to six."""
        rng = random.Random(3)
        for n in (2, 3, 4, 5, 6):
            cases = labelled(n) if n < 4 else [[e for e in combinations(range(n), 2) if rng.random() < .5]]
            for bars in range(3, 6*n if n < 5 else 2*n+3):
                a, b = bars//2, (bars-1)//2
                for edges in cases:
                    m = wb.woven(n, edges, a, b)
                    self.assertEqual(len(m.size), bars)
                    self.assertEqual(sum(m.size), 6*n+2*bars-5)
                    self.assertEqual(max(m.size), max(longest(n, a), longest(n, b), 3))
                    realizes(self, m, n, edges, n < 4 or bars in (3, 2*n+1))
                self.assertTrue(max(m.size) == 3 or bars < 6*n-1)

    def test_the_law_in_numbers(self):
        """The bars times the places of the longest bar stay between n and 24n, and below 12n+8 up to 2n+2 bars."""
        for n in range(2, 90):
            for bars in range(3, 6*n):
                top = max(longest(n, bars//2), longest(n, (bars-1)//2), 3)
                self.assertGreaterEqual(bars*(bars-1)*top**2, n*(n-1))
                self.assertTrue(n <= bars*top <= (12*n+8 if bars <= 2*n+2 else 24*n))

    def test_posts_are_the_missing_moves(self):
        """With one piece per state the only rule between a left piece and a top piece is one post or nothing."""
        for n in (3, 4, 5):
            for edges in graphs(n):
                m = wb.relay(wb.relay(wb.rulers(n, edges), 1, range(3, 3*n-1, 3)), 0, range(3, 3*n-1, 3))
                self.assertEqual((len(m.size), max(m.size)), (2*n+1, 5 if n > 2 else 4))
                for i, j in product(range(n), repeat=2):
                    post = 0 if i == j or (i, j) in edges else 1
                    self.assertEqual(len(m.no[i, n+j]), post)
                near = {(i, j): bad for (i, j), bad in m.no.items() if j == 2*n or i < n <= j or j == i+1}
                self.assertEqual(wb.poses(m), wb.poses(m._replace(no=near)))        # bars of one side touch their neighbours only


class Limits(unittest.TestCase):
    def test_two_places_give_trees(self):
        """Every piece of a machine with two places per bar has the shape of a point."""
        rng = random.Random(9)
        for _ in range(150):
            n = rng.randrange(1, 8)
            rate = rng.choice((.05, .1, .2))
            no = {(i, j): {(a, b) for a in (0, 1) for b in (0, 1) if rng.random() < rate} for i, j in combinations(range(n), 2)}
            for piece in parts(wb.poses(wb.Machine((2,)*n, no, None)), steps):
                self.assertEqual(cubes(piece), [1])


if __name__ == '__main__':
    unittest.main()
