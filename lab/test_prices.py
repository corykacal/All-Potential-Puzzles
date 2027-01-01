"""Run python -B -m unittest lab.test_prices. No files are generated."""
import unittest
from itertools import product
from math import inf

if __package__:
    from .prices import Board, census, chain, extremal
else:
    from prices import Board, census, chain, extremal


def brute_bad(g, p):
    """Enumerate all affordable physical walks. Stop at the first goal visit."""
    cost = [w+p[v]-p[u] for u,v,w in g.edges]
    assert all(x > 0 for x in cost)
    result = {}
    stack = [(0, 0, 0)]
    while stack:
        u, paid, k = stack.pop()
        if u == g.t:
            result[k] = min(result.get(k, inf), paid)
            continue
        for (a,b,_), c in zip(g.edges, cost):
            if paid+c > p[-1]-p[0]+g.B:
                continue
            if u == a:
                stack.append((b, paid+c, k))
            if u == b:
                stack.append((a, paid+c, k+1))
    return {k:v for k,v in result.items() if k}


class PriceTests(unittest.TestCase):
    def audit(self, g, p):
        # Replay the physical row IDs without using the engine's adjacency.
        bad = g.cheapest_bad(p)
        # Independent first-backward split from price_limits.md §2.
        remaining = [inf]*g.t+[0]
        for _ in range(g.t):
            for a,b,w in g.edges:
                c = w+p[b]-p[a]
                remaining[a] = min(remaining[a], remaining[b]+c)
                remaining[b] = min(remaining[b], remaining[a]+c)
        split = min((g.prefix[b]+p[b]-p[0]+w+p[b]-p[a]+remaining[a]
                     for a,b,w in g.edges if b != g.t), default=inf)
        self.assertEqual(bad.price if bad else inf, split)
        if bad:
            u = paid = 0
            for row in bad.rows:
                self.assertNotEqual(u, g.t)
                a,b,w = g.edges[abs(row)-1]
                self.assertEqual(u, a if row > 0 else b)
                u = b if row > 0 else a
                paid += w+p[b]-p[a]
            self.assertEqual((u, paid), (g.t, bad.price))
            self.assertTrue(any(x < 0 for x in bad.rows))
        actual = brute_bad(g, p)
        self.assertEqual(g.safe(p), not actual)
        if actual:
            self.assertEqual(bad.price, min(actual.values()))
        layers = g.layers(p, max(actual, default=1))
        self.assertEqual(layers[1], g.one(p))
        for k in range(1, len(layers)):
            self.assertEqual(layers[k] if layers[k] <= g.cap(p) else inf, actual.get(k, inf))
        if all(l+r <= g.B+1 for l,r in zip(g.prefix, g.suffix)):
            self.assertEqual(g.one(p) > g.cap(p), not actual)

    def test_sharp_boundary(self):
        g,p = chain(2)
        self.assertEqual(g.cap(p), 8)
        self.assertEqual(g.one(p), 9)
        self.assertEqual(g.cheapest_bad(p), (8, (1,-3,-2,4)))
        self.assertEqual(g.prefix[2]+g.suffix[2], g.B+2)
        self.audit(g,p)
        # Decrease only the feeder price by one. Now the offending vertex
        # lies exactly at B+1 and a single backward use qualifies at equality.
        edges = list(g.edges)
        edges[-2] = (0,1,2)
        h = Board(5,edges,4)
        self.assertEqual(max(x+y for x,y in zip(h.prefix,h.suffix)), h.B+1)
        self.assertEqual(h.one(p), h.cap(p))
        self.audit(h,p)
        self.assertEqual(g.optimal(strict=True)[-1], 5)
        self.assertEqual(g.optimal()[-1], -1)

    def test_unbounded_number_of_reversals(self):
        for k in range(2,36):
            g,p = chain(k)
            prices = g.layers(p,k)
            self.assertGreater(min(prices[1:k]), g.cap(p))
            self.assertEqual(prices[k], g.cap(p))
            self.assertEqual(g.cheapest_bad(p).price, prices[k])
            self.assertEqual(sum(x+y > g.B+1 for x,y in zip(g.prefix,g.suffix)), k-1)

    def test_small_walks_and_potentials(self):
        # The candidate range covers the optimum: all vertices lie on the
        # 2-edge chain, each increment >= 1-B and local p(t) <= 4 for B<=3.
        for B in range(4):
            for a,b,c in product(range(B+1),range(B+1),[None,*range(B+1)]):
                g = Board(3,[(0,1,a),(1,2,b)]+([] if c is None else [(0,2,c)]),B)
                best, strict = inf, inf
                for x,y in product(range(1-B,5+B),range(2-2*B,5)):
                    if min(a+x,b+y-x,(c+y if c is not None else 1)) < 1:
                        continue
                    p = (0,x,y)
                    self.audit(g,p)
                    if not brute_bad(g,p):
                        best = min(best,y)
                        if 0 < x < y:
                            strict = min(strict,y)
                self.assertEqual(g.optimal()[-1], best)
                self.assertEqual(g.optimal(strict=True)[-1], strict)
                self.assertTrue(g.safe(g.local()))

    def test_first_hit_parallel_and_decreasing_potential(self):
        direct = Board(2, [(0,1,4)], 4)
        self.assertEqual(direct.optimal(), (0,-3))
        self.assertIsNone(direct.cheapest_bad((0,-3)))
        self.assertEqual(direct.one((0,-3)), inf)
        g = Board(3,[(0,1,4),(0,1,3),(1,2,1)],4)
        self.audit(g, (0,-2,-1))
        self.audit(g, (10,8,9))
        h = Board(4,[(0,2,0),(1,2,0),(1,3,0)],2)
        self.assertEqual(h.prefix[-1], inf)
        self.audit(h,(0,0,1,1))
        self.assertFalse(h.safe((0,0,1,1)))
        with self.assertRaises(ValueError):
            h.optimal()

    def test_extremal_savings(self):
        for n in range(2,11):
            for B in range(11):
                g,saving = extremal(n,B)
                best = g.optimal()
                self.assertTrue(g.safe(best))
                self.assertEqual(g.local()[-1]-best[-1], saving)
        for B in range(5):
            small = census(3,B)
            self.assertEqual(small["winners"]["all"][0], extremal(3,B)[1])
        medium = census()
        self.assertEqual(medium["trimmed_solvable"], 29651)
        self.assertEqual(medium["all_arcs_active"], 6516)
        self.assertEqual(medium["within_B_plus_one"], 18129)
        self.assertEqual({key:r[0] for key,r in medium["winners"].items()},
                         {"all":9, "active":8, "all strict":4, "active strict":4})

    def test_peak_cap_tradeoff(self):
        # price_limits.md §6. A minimum-cap witness with peak B dominates
        # larger peaks. Enumerate the entire remaining box of positive prices.
        for q in range(3,7):
            B = 2*q-1
            g = Board(5,[(0,1,0),(0,2,0),(1,4,0),(2,4,0),(3,4,0),(1,3,B),(2,3,q)],B)
            self.assertEqual(g.cap(g.optimal()),3*q)
            pairs = set()
            for a,b in product(range(1,B+1),repeat=2):
                for c in range(max(a-B,b-q)+1, min(a,b+B-q)+1):
                    for t in range(max(a,b,c)+1, min(a,b,c)+B+1):
                        p = (0,a,b,c,t)
                        if g.safe(p):
                            pairs.add((max(g.prices(p)),g.cap(p)))
            front = {(u,c) for u,c in pairs if not any(v<=u and d<=c and (v,d)!=(u,c) for v,d in pairs)}
            self.assertEqual(front, {(B-h,3*q+h) for h in range((q-1)//2+1)})

    def test_invalid(self):
        for args in [(1,[],1),(2,[],-1),(3,[(1,0,0)],0),(2,[(0,1,-1)],3),
                     (2,[(0,1,4)],3),(2,[(0,1,True)],3),(3,[(0,1,0.5)],1)]:
            with self.assertRaises(ValueError):
                Board(*args)
        for p in [(0,), (0,0), (0,1.5)]:
            with self.assertRaises(ValueError):
                Board(2,[(0,1,0)],1).safe(p)


if __name__ == "__main__":
    unittest.main()
