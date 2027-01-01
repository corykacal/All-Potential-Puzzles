"""Compare optimal control counts and inspect the compiled component and loop maps."""
import unittest
from itertools import combinations
from unittest.mock import patch

if __package__:
    from . import diagram_cost as dc
    from .filtration import below
    from .test_merger_slots import components
    from .test_loop_space import first_betti
else:
    import diagram_cost as dc
    from filtration import below
    from test_merger_slots import components
    from test_loop_space import first_betti


def square(one, other):
    return {(0, 2): one, (0, 3): one, (1, 2): one, (1, 3): other}


class Costs(unittest.TestCase):
    def test_zero(self):
        for kind, flip in [('set', (1, 0)), ('binary', (2, 1))]:
            plan = dc.minimum(dc.diagram(kind, [2, 2], {(0, 1): flip}))
            self.assertEqual(plan.grades, ((), ()))
            self.assertEqual(plan.records[0].maps[1, 0], flip)
            self.assertEqual(set(dc.housing(plan)[1]), {()})
        for kind in ('set', 'binary'):
            kit = dc.housing(dc.minimum(dc.diagram(kind, [0], {})))
            self.assertEqual(kit[3], {})

    def test_detents(self):
        r = dc.diagram('set', range(5), {(i, i+1): range(i) for i in range(4)})
        self.assertIsNone(dc.minimum(r, positions=1))
        for k in range(2, 6):
            self.assertEqual(dc.minimum(r, positions=k).count, (k+2)//(k-1))

    def test_sharing(self):
        def merger(a, b):
            return dc.diagram('pointed', (2, a, b, 1),
                              {(0, 1): (0, a-1), (0, 2): (0, b-1),
                               (1, 3): (0,)*a, (2, 3): (0,)*b})
        left, right = merger(1, 2), merger(2, 1)
        self.assertEqual([dc.minimum(r).count for r in (left, right)], [1, 1])
        both = dc.minimum(left, right)
        self.assertEqual(both.count, 2)
        self.assertEqual(set(dc.housing(both)[1]), set(dc.housing(both, 1)[1]))

    def test_four_settings(self):
        for kind, i, j in [('set', (0,), (1,)), ('pointed', (0, 1), (0, 2)),
                           ('binary', (1,), (3,))]:
            sizes = [len(i)]*2+[len(i)+1]*2
            for same in (True, False):
                r = dc.diagram(kind, sizes, square(i, i if same else j))
                self.assertEqual(dc.minimum(r).count, 1 if same else 2)
                self.assertEqual(dc.minimum(r, positions=2).count, 1 if same else 3)
        # A bijective exceptional map forces even the two upper settings incomparable.
        r = dc.diagram('set', [2]*4, square((0, 1), (1, 0)))
        self.assertEqual(dc.minimum(r, positions=2).count, 4)

    def test_common_trial(self):
        r = dc.diagram('pointed', [2, 2, 3, 3], square((0, 1), (0, 2)))
        plan = dc.minimum(r)
        board, caps, _, marks = dc.housing(plan)
        for j, g in enumerate(plan.grades):
            limit = [(a-b)/2 for a, b in zip(caps[g][1:], board.offsets, strict=True)]
            ids = [k for k in range(board.n) if below([row[k] for row in board.rows], limit)]
            parts = components(board.n, [(u, v) for u, v in combinations(ids, 2)
                                         if below([row[u]+row[v] for row in board.rows], limit)])
            labels = [parts[marks[g, k]] for k in range(r.sizes[j])]
            self.assertEqual(len(set(labels)), r.sizes[j])
            self.assertEqual(set(labels), {parts[k] for k in ids})
            self.assertEqual(labels[0], parts[marks[(0, 0), 0]])
            for (i, t), arrow in r.maps.items():
                if t == j:
                    for k, image in enumerate(arrow):
                        self.assertEqual(parts[marks[plan.grades[i], k]], labels[image])

    def test_binary(self):
        r = dc.diagram('binary', [2, 1, 1, 0],
                       {(0, 1): (1, 0), (0, 2): (0, 1), (1, 3): (0,), (2, 3): (0,)})
        plan = dc.minimum(r)
        self.assertEqual(plan.count, 2)
        calls = []
        build = dc.realize

        def inspect(*args):
            calls.append(build(*args))
            return calls[-1]

        with patch.object(dc, 'realize', inspect):
            _, caps, _, ids = dc.housing(plan)
        kit, = calls
        self.assertEqual([first_betti(kit.grades, g, 2) for g in plan.grades], list(r.sizes))
        self.assertEqual(len(caps), 4)
        # Reduce the marked source loops modulo actual triangle boundaries at each middle.
        for j in (1, 2):
            g = plan.grades[j]
            faces = [s for s in kit.grades if below(kit.grades[s], g)]
            code = {s: 1 << k for k, s in enumerate(faces) if len(s) == 2}
            span = {}

            def reduce_chain(x):
                while x and x.bit_length() in span:
                    x ^= span[x.bit_length()]
                return x

            for f in faces:
                if len(f) == 3:
                    x = reduce_chain(sum(code[e] for e in combinations(f, 2)))
                    if x:
                        span[x.bit_length()] = x

            def petal(a):
                return sum(code[e] for e in combinations((0, 2*a-1, 2*a), 2))

            y = petal(ids[g, 0])
            self.assertTrue(reduce_chain(y))
            for k, bit in enumerate(r.maps[0, j]):
                x = petal(ids[plan.grades[0], k])
                self.assertEqual(reduce_chain(x ^ (bit*y)), 0)

    def test_partial_proposal(self):
        r = dc.diagram('set', [1]*3, {(0, 1): (0,)})
        self.assertEqual(dc.extend(r, [(1, 2)]).maps[0, 2], (0,))
        self.assertEqual(dc.extend(r, []).maps, r.maps)
        with self.assertRaises(ValueError):
            dc.extend(r, [(2, 3)])
        self.assertEqual(list(dc.images(0, 0)), [()])
        self.assertEqual(list(dc.images(0, 1)), [])
        self.assertEqual(list(dc.images(2, 2)), [(0, 0), (0, 1), (1, 0), (1, 1)])

    def test_large_forced_inverse(self):
        d = 48
        u = tuple(1 << j for j in range(d))
        cols = tuple(x ^ (x >> 1) for x in u)
        r = dc.diagram('binary', [d, d], {(0, 1): cols})
        plan = dc.minimum(r)
        self.assertEqual(plan.count, 0)
        inv = plan.records[0].maps[1, 0]
        self.assertEqual(tuple(dc.evaluate('binary', cols, x) for x in inv), u)
        self.assertEqual(dc.minimum(dc.diagram('binary', [d, d], {})).count, 0)
        for kind, zero in [('binary', (0,)*d), ('set', (0,)*d)]:
            self.assertEqual(dc.minimum(dc.diagram(kind, [d]*2, {(1, 0): zero})).count, 1)
        self.assertEqual(next(dc.images(1 << d, d)), (0,)*d)

    def test_invalid(self):
        for kind, arrow in [('set', (1,)), ('binary', (2,)), ('pointed', (1,))]:
            with self.assertRaises(ValueError):
                dc.diagram(kind, [1, 1], {(0, 1): arrow})
        with self.assertRaises(ValueError):
            dc.diagram('binary', [1]*3, {(0, 1): (1,), (1, 2): (0,), (0, 2): (1,)})


if __name__ == '__main__':
    unittest.main()
