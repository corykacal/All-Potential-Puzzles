"""Check the presentation that survives the actual caps at each setting."""
from itertools import product, pairwise
from math import gcd, lcm
import unittest

if __package__:
    from .universal_panel import projection_panel, graded, universal_ranks
    from .filtration import below
else:
    from universal_panel import projection_panel, graded, universal_ranks
    from filtration import below


def read_relations(kit):
    """Read each surviving private disk around its ring of quadrilaterals."""
    def paid(i):
        return below(kit.model.caps(1, [row[i] for row in kit.model.rows]), kit.caps)
    quads = {edges[2]: (q, edges[0]) for q, edges in kit.boundaries.items()
             if len(edges) == 4 and kit.ends[edges[0]] == kit.ends[kit.generators[0]]}
    answer = []
    for d, rim in kit.boundaries.items():
        if not rim or not all(e in quads for e in rim):
            continue
        if any(paid(quads[e][0]) != paid(d) for e in rim):
            raise AssertionError("A disk appeared piecemeal")
        if paid(d):
            steps = [kit.generators.index(quads[e][1]) for e in rim[2:]]
            answer.append(tuple(x-y for x, y in zip(steps[::2], steps[1::2])))
    return answer


class UniversalPanel(unittest.TestCase):
    def test_universal_ranks(self):
        # Two unrelated sources may coincide. Their common successor must be later.
        self.assertEqual(universal_ranks([(0, 1), (1, 0)]), ((), ()))
        self.assertEqual(universal_ranks([(0, 1), (1, 0), (1, 1)]), ((0,), (0,), (1,)))
        fork = [(0, 0), (0, 1), (1, 0)]
        self.assertEqual(len(universal_ranks(fork)[0]), 2)
        self.assertIsNone(universal_ranks(fork, 1))
        chain = [(i,) for i in range(4)]
        self.assertEqual(universal_ranks(chain), tuple(chain))
        self.assertEqual(len(universal_ranks(chain, 2)[0]), 3)

    def test_square(self):
        p = projection_panel(1, [(1,)*12], product(range(2), repeat=2))
        self.assertEqual(len({id(k.model) for k in p.kits.values()}), 1)
        self.assertEqual(len({k.caps[:-2] for k in p.kits.values()}), 1)
        word = p.encode({(0, 0): [1], (1, 0): [1]*4, (0, 1): [-1]*3})
        for q, kit in p.kits.items():
            self.assertEqual((kit.model.n, len(kit.caps)), (743, 11))
            active = read_relations(kit)
            self.assertEqual(active, [w for t, w in p.relations if below(t, q)])
            dead = {w[0] for w in active if len(w) == 1}
            self.assertEqual(dead, {i+1 for i, u in enumerate(p.settings) if not below(q, u)})
            # Cyclic factors after projection. Check two different markings.
            for w, expected in [(word, [12, 4, 3, 1]), (p.encode({(1, 1): [1]*6}), [2]*4)]:
                order = lcm(*(12//gcd(12, w.count(i)-w.count(-i))
                              for i in range(1, 5) if i not in dead))
                self.assertEqual(order, expected[p.settings.index(q)])
                for a, b in pairwise(kit.loop(w)):
                    self.assertTrue(below(kit.model.caps(1, [row[a]+row[b]
                                                             for row in kit.model.rows]), kit.caps))

    def test_signed_factors_and_failures(self):
        p = projection_panel(2, [(1, 2, -1, -2, 1)], [(1,), (4,)], linear=True)
        for q, kit in p.kits.items():
            self.assertEqual(read_relations(kit), [w for t, w in p.relations if below(t, q)])
        self.assertEqual(p.encode({(4,): [-1, 2]}), (-3, 4))
        self.assertEqual(len(projection_panel(1, [], [()]).kits[()].caps), 9)
        with self.assertRaises(ValueError):
            p.encode({(2,): [1]})
        with self.assertRaises(ValueError):
            graded(2, [((1,), [1])], [(1, 1)])
        with self.assertRaises(ValueError):
            projection_panel(1, [(2,)], [(0,)])


if __name__ == '__main__':
    unittest.main()
