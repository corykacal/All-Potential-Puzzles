"""Finite checks for research/spaces/row_trades.md. No LP library required."""
from dataclasses import replace
from itertools import combinations
import unittest

if __package__:
    from . import row_trades as rt, turn_orders
else:
    import row_trades as rt
    import turn_orders


def demand(model, setting, digits):
    return model.demands.index((setting, rt.mask_of(model.n, map(int, digits))))


def grid(k):
    """Strict lower cost plus the tied rows, omitting the tied columns."""
    weights = [[0]*k for _ in range(k)]
    for i in range(k-1):
        for j in range(k-1):
            v = 3**(i*(k-1)+j)
            weights[i][j] = v
            weights[i][-1] -= v
            weights[-1][j] -= v
            weights[-1][-1] += v
    x = sum(weights, [])
    big = 1+sum(map(abs, x))
    faces = [rt.indices(s) for s in range(1 << (k*k))
             if rt.dot([big+t for t in x], s) < k*big]
    faces.extend(tuple(range(i*k, (i+1)*k)) for i in range(k))
    return rt.Model(k*k, [faces])


class Trades(unittest.TestCase):
    def clique(self, m, selected, binary=False):
        ids = [demand(m, s, x) for s, pattern in enumerate(selected) for x in pattern.split()]
        edges = {frozenset(j for j, _, _ in cut) for cut in m.pairs()}
        for i, j in combinations(ids, 2):
            if {i, j} in edges:
                continue
            s, x = m.demands[i]
            t, y = m.demands[j]
            self.assertTrue(binary and s == 0 and t == 1 and (
                (x in m.legal[1] and y in m.legal[2]) or
                (y in m.legal[0] and x in m.legal[2])))
        return ids

    def test_three_cap_count(self):
        m = rt.example('switch')
        anchors = self.clique(m, ['023 125 136 056', '015 26 47'])
        pairs = [set() for _ in m.demands]
        for (i, _, _), (j, _, _) in m.pairs():
            pairs[i].add(j)
            pairs[j].add(i)
        binary = [s.copy() for s in pairs]
        for i, (s, x) in enumerate(m.demands):
            for j, (t, y) in enumerate(m.demands):
                if {s, t} == {0, 1} and x in m.legal[t] and y in m.legal[2]:
                    binary[i].add(j)
                    binary[j].add(i)

        def assign(groups, left):
            if not left:
                return True
            best = None
            for i in left:
                available = [c for c, group in groups.items()
                             if group.isdisjoint((pairs if c in free else binary)[i])]
                if not available:
                    return False
                if best is None or len(available) < len(best):
                    best, which = available, i
            for c in best:
                groups[c].add(which)
                if assign(groups, left - {which}):
                    return True
                groups[c].remove(which)
            return False

        for free in combinations(anchors, 3):
            self.assertFalse(assign({i: {i} for i in anchors}, set(range(len(pairs))) - set(anchors)))
        result = m.solve()
        rows = tuple((w, (17, 14, 17) if b == (16, 14, 17) else b) for w, b in result.rows)
        self.assertEqual(sum(len(set(b)) >= 3 for _, b in rows), 4)
        self.assertTrue(m.verify(replace(result, rows=rows)))

    def test_switch(self):
        m = rt.example('switch')
        a, b, h = m.legal
        self.clique(m, ['023 125 136 056', '015 26 47'])
        self.clique(m, ['012 134 046 57', '014 136 257', '035'], binary=True)
        r = m.solve()
        self.assertEqual((len(m.demands), len(r.cuts), len(r.rows)), (78, 1353, 7))
        self.assertTrue(m.verify(r))
        low = {rt.mask_of(8, f) for f in turn_orders.supports(turn_orders.settings(0, 0))} | {0}
        self.assertEqual(low, a & b)
        self.assertTrue((a | b) <= h)
        self.assertEqual(low, {x for x in range(256)
                               if all(rt.dot(w, x) <= min(c[:2]) for w, c in r.rows)})
        for t, s in enumerate(('012 134 046 037', '124 025 136 067')):
            self.clique(m, ['']*t + [s])
            for face in s.split():
                self.assertIn(rt.mask_of(8, map(int, face)), h)
        self.assertEqual(len(turn_orders.DUAL), 8)
        self.assertFalse(m.verify(replace(r, rows=r.rows[1:])))
        self.assertFalse(m.verify(replace(r, cuts=())))

    def test_order_five(self):
        m = rt.example('five')
        self.clique(m, ['012 034 236 146 57'])
        r = m.solve()
        self.assertEqual((len(m.demands), len(r.cuts), len(r.rows)), (34, 233, 5))
        self.assertTrue(m.verify(r))

    def test_sharp(self):
        for n in range(3, 8):
            m = rt.Model(n, [[(j,) for j in range(n)] + [(i, (i+2) % n)] for i in range(n)])
            subset = [m.demands.index((i, rt.mask_of(n, ((i+1) % n, (i+2) % n)))) for i in range(n)]
            _, cut = m.separate(subset)
            self.assertEqual({i for i, _, _ in cut}, set(subset))
            for i in subset:
                row, _ = m.separate(j for j in subset if j != i)
                self.assertIsNotNone(row)
            big = 3 << n
            rows = tuple(m.row(tuple(big+s*(1 << j) for j in range(n))) for s in (1, -1))
            self.assertTrue(m.verify(rt.Result(rows, (cut,))))

    def test_long_trade(self):
        m = grid(3)
        self.assertFalse(list(m.pairs()))
        r = m.solve()
        self.assertEqual(len(r.rows), 2)
        self.assertEqual(len(r.cuts), 1)
        self.assertEqual(sum(v for _, _, v in r.cuts[0]), 3)
        self.assertTrue(m.verify(r))
        self.assertFalse(m.verify(replace(r, cuts=(r.cuts[0][:-1],))))

    def test_full(self):
        m = rt.Model(2, [[(0, 1)]])
        self.assertEqual(m.solve().rows, ())
        self.assertTrue(m.verify(m.solve()))

    def test_all_four_stage_targets(self):
        families = {1}  # bit zero records the empty support
        for i in range(1, 16):
            families |= {s | (1 << i) for s in families
                         if all((s >> (i ^ (1 << j))) & 1 for j in rt.bits(i))}
        self.assertEqual(len(families), 167)
        for s in families:
            m = rt.Model(4, [[rt.indices(j) for j in rt.bits(s)]])
            self.assertTrue(m.verify(m.solve()))


if __name__ == '__main__':
    unittest.main()
