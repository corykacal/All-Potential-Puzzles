"""Checks of research/universal/bar_groups.md.  python -B lab/test_bar_groups.py"""
import itertools
import os
import random
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bar_groups as bg


def cosets(q, s):
    """Cosets of the subgroup of s, as sets of elements, without using the retractions."""
    sub, todo = {q.one}, [q.one]
    while todo:
        a = todo.pop()
        for v in s:
            b = q.mul(a, q.gen(v))
            if b not in sub:
                sub.add(b)
                todo.append(b)
    left, out = set(q.elements()), []
    while left:
        c = frozenset(q.mul(min(left), h) for h in sub)
        out.append(c)
        left -= c
    return out


class Cosets(unittest.TestCase):
    def test_group_and_retractions(self):
        q = bg.Quotient('abc', ('ab',), 3)
        rng = random.Random(5)
        every = list(q.elements())
        for _ in range(300):
            a, b, c = (rng.choice(every) for _ in range(3))
            self.assertEqual(q.mul(q.mul(a, b), c), q.mul(a, q.mul(b, c)))
            self.assertEqual(q.mul(a, q.inv(a)), q.one)
            for s in ('', 'a', 'bc', 'ac'):
                self.assertEqual(q.keep(s, q.mul(a, b)), q.mul(q.keep(s, a), q.keep(s, b)))
        ab = q.mul(q.gen('a'), q.gen('b')), q.mul(q.gen('b'), q.gen('a'))
        ac = q.mul(q.gen('a'), q.gen('c')), q.mul(q.gen('c'), q.gen('a'))
        self.assertEqual(ab[0], ab[1])
        self.assertNotEqual(ac[0], ac[1])

    def test_meeting_rule(self):
        """The rule by two projections agrees with real intersections of cosets."""
        for letters, joined, m in (('abc', ('ab',), 2), ('abc', ('ab', 'bc'), 3)):
            q = bg.Quotient(letters, joined, m)
            subsets = [''.join(s) for k in range(len(letters) + 1) for s in itertools.combinations(letters, k)]
            table = {s: cosets(q, s) for s in subsets}
            rng = random.Random(3)
            for _ in range(600):
                s, t = rng.choice(subsets), rng.choice(subsets)
                c, d = rng.choice(table[s]), rng.choice(table[t])
                self.assertEqual(q.meet(s, q.coset(s, min(c)), t, q.coset(t, min(d))), bool(c & d))


class Covers(unittest.TestCase):
    def test_all_small_graphs(self):
        """Every pose allowed by the pair rules is one cube of the cover, and steps are faces."""
        cases = [(n, 2) for n in (1, 2, 3)] + [(1, 3), (2, 3)]
        for n, m in cases:
            letters = 'abc'[:n]
            pairs = [''.join(p) for p in itertools.combinations(letters, 2)]
            for k in range(len(pairs) + 1):
                for joined in itertools.combinations(pairs, k):
                    self.check(bg.Quotient(letters, joined, m))

    def test_four_letters(self):
        self.check(bg.Quotient('abcd', ('ab', 'bc', 'cd', 'da'), 2))
        self.check(bg.Quotient('abcd', ('ab', 'bc', 'cd'), 2))

    def check(self, q):
        cover = bg.Cover(q)
        machine = cover.machine()
        poses = list(machine.poses())
        cliques = list(cover.cliques())
        cubes = {(a, s): cover.pose(a, s) for a in q.elements() for s in cliques}
        self.assertEqual(len(set(cubes.values())), len(cubes))
        self.assertEqual(set(poses), set(cubes.values()))
        self.assertEqual(len(poses), len(set(poses)))
        faces = set()
        for (a, s), p in cubes.items():
            for v in s:
                rest = tuple(u for u in s if u != v)
                faces |= {(p, cubes[a, rest]), (p, cubes[q.mul(a, q.gen(v)), rest])}
        steps = {(p, r) for p in poses for _, r in machine.steps(p)}
        self.assertEqual(steps, faces | {(b, a) for a, b in faces})


class Pieces(unittest.TestCase):
    def test_torus_with_a_hole(self):
        x = bg.HOLED_TORUS
        self.assertTrue(x.local_isometry())
        r = x.realize(2)
        self.assertTrue(r['embedded'] and r['clean'] and r['piece'])
        self.assertEqual((r['parts'], r['sheets'], r['cubes'], r['reachable']), (4, 32, 480, 480))

    def test_graph(self):
        theta = bg.Labelled([(0, v, 1) for v in 'abc'], ())
        r = theta.realize(2)
        self.assertTrue(r['embedded'] and r['clean'] and r['piece'])

    def test_twisted_product(self):
        """Two corners, eight edges, eight squares. A shallow cover is not embedded, a good one is a machine."""
        x = bg.TWISTED
        self.assertTrue(x.local_isometry())
        self.assertFalse(x.realize(3)['embedded'])
        self.assertTrue(x.realize(2)['piece'])


class Squares(unittest.TestCase):
    def shuffled(self, squares, seed):
        """Forget all names: number the corners at random, turn and mirror the squares."""
        rng = random.Random(seed)
        corners = sorted({v for q in squares for v in q})
        name = dict(zip(corners, rng.sample(range(len(corners)), len(corners))))
        out = [tuple(name[v] for v in (q if rng.random() < .5 else q[::-1])) for q in squares]
        rng.shuffle(out)
        return bg.Complex(out)

    def test_surfaces_from_plain_squares(self):
        for rows, chi, oriented, counts in ((bg.GENUS_TWO, -2, True, (14, 32, 16)), (bg.SIX_CROSSCAPS, -4, False, (16, 40, 20))):
            cx = self.shuffled(bg.product_squares(rows), 7)
            self.assertEqual((len(cx.corners), len(cx.edges), len(cx.squares)), counts)
            self.assertEqual(cx.surface(), (chi, oriented, True))
            self.assertEqual(cx.faults(), set())
            r = bg.report(cx)
            self.assertEqual(r['parts'], 2)
            self.assertTrue(r['exact'] and r['piece'])
            self.assertEqual(r['poses'], sum(counts))
            # One part for each wall loses too much.
            self.assertFalse(bg.report(cx, [frozenset([w]) for w in cx.walls])['piece'])

    def test_five_bars_as_three_parts(self):
        """The surface of genus two made by five bars and five studs, from its 128 squares alone."""
        cx = bg.Complex(*bg.bars_to_squares(*bg.FIVE_BARS))
        self.assertEqual(cx.surface(), (-2, True, True))
        small = frozenset((0, 4))
        first = frozenset((1, 2, 8, 11, 12, 13, 14, 17, 19, 20, 22, 23))
        r = bg.report(cx, [small, first, frozenset(cx.walls) - small - first])
        self.assertTrue(r['exact'])
        self.assertEqual((r['parts'], r['poses']), (3, 126 + 256 + 128))

    def test_faults(self):
        strip = [(0, 1, 11, 10), (1, 2, 12, 11), (2, 10, 0, 12)]
        self.assertIn('a wall has one side', bg.Complex(strip).faults())
        self.assertEqual(bg.Complex([(0, 1, 2, 3)]).faults(), set())


if __name__ == '__main__':
    unittest.main()
