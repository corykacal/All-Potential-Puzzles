"""Independent checks of the presentation discs, orientation and travel costs."""
from fractions import Fraction as F
from itertools import combinations, pairwise
import unittest

if __package__:
    from .loop_space import attach, presentation, realize
    from .filtration import below
else:
    from loop_space import attach, presentation, realize
    from filtration import below


def first_betti(grades, g, p):
    """Boundary rank from oriented triangles, independent of the relator encoding."""
    present = [s for s, birth in grades.items() if below(birth, g)]
    edges = [s for s in present if len(s) == 2]
    edge = {s: i for i, s in enumerate(edges)}
    pivots = {}
    for f in present:
        if len(f) != 3:
            continue
        v = [0]*len(edges)
        for i, e in enumerate(combinations(f, 2)):
            v[edge[e]] = (-1)**i
        for i in range(len(v)):
            if v[i] % p:
                if i not in pivots:
                    pivots[i] = [x*pow(v[i], -1, p) % p for x in v]
                    break
                v = [(a-v[i]*b) % p for a, b in zip(v, pivots[i])]
    return len(edges)-sum(len(s) == 1 for s in present)+1-len(pivots)


class LoopSpace(unittest.TestCase):
    def test_torsion(self):
        for k in range(1, 8):
            data = attach([()], [((), [1]*k)])
            for p in (2, 3, 5, 7):
                self.assertEqual(first_betti(data, (), p), int(k % p == 0))

    def test_dial(self):
        kit = realize([(0,), (1,)], [((2,), [1, -2])], [(0,), (1,), (2,)])
        self.assertEqual([first_betti(kit.grades, g, 2) for g in kit.caps], [1, 2, 1])
        self.assertEqual(len(kit.radius), 20)
        self.assertEqual(len(set(b[:-1] for b in kit.caps.values())), 1)
        for x in (1, 2):
            a, b = kit.loop([x])[2:4]
            price = kit.model.caps(1, [v[a]+v[b] for v in kit.model.rows])
            for g, caps in kit.caps.items():
                self.assertEqual(below(price, caps), x == 1 or g != (0,))
        with self.assertRaises(ValueError):
            realize([(2,)], [((1,), [1])], [(0,)])

    def test_marked_loops(self):
        comm = [1, 2, -1, -2]
        kit = presentation(2, [comm])
        self.assertEqual(first_betti(kit.grades, (), 2), 2)
        self.assertEqual((kit.model.n, len(kit.radius)), (648, 19))
        self.assertEqual(min(kit.radius), F(1, 436))
        trace = kit.loop(comm)
        self.assertEqual(len(trace), 49)
        self.assertEqual(trace, kit.loop([-x for x in reversed(comm)])[::-1])
        for a, b in pairwise(trace):
            price = kit.model.caps(1, [v[a]+v[b] for v in kit.model.rows])
            self.assertTrue(below(price, kit.caps[()]))
        with self.assertRaises(ValueError):
            kit.loop([0])

    def test_nonabelian(self):
        # A finite quotient detects a nontrivial commutator invisible in homology.
        relators = ([1, 1], [2, 2, 2], [1, 2, 1, 2])
        data = attach([(), ()], [((), w) for w in relators])
        self.assertEqual(first_betti(data, (), 2), 1)
        self.assertEqual(first_betti(data, (), 3), 0)
        cycles = {1: (1, 0, 2), 2: (1, 2, 0), -1: (1, 0, 2), -2: (2, 0, 1)}
        def act(word):
            values = (0, 1, 2)
            for x in word:
                values = tuple(cycles[x][i] for i in values)
            return values
        for word in relators:
            self.assertEqual(act(word), act([]))
        self.assertNotEqual(act([1, 2, -1, -2]), act([]))

    def test_bills(self):
        kit = presentation(1, [])
        self.assertEqual(kit.model.n, 12)
        mu = min(kit.radius)
        e = mu/(8*kit.model.n*kit.model.height*(4*kit.model.n+1))
        for u in (F(0), F(1, 48), F(1, 2), F(1)):
            for gap in (0, e):
                path = kit.sample(kit.loop([1])[:2], u, gap)
                self.assertTrue(all(x+mu/2 < y for x, y in zip(kit.model.bill(path), kit.caps[()])))
        self.assertTrue(kit.model.contains(path))


if __name__ == '__main__':
    unittest.main()
