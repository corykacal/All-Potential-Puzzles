"""Check both finite certificates against independent LPs and tiny graph searches."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import unittest

if __package__:
    from .rate_machine import Graph, Mesh, build, compare, demo, extrema, gate, order_for, period
    from .test_rate_prior import gate as rotation
else:
    from rate_machine import Graph, Mesh, build, compare, demo, extrema, gate, order_for, period
    from test_rate_prior import gate as rotation


def direct(graph):
    """Enumerate simple directed cycles and parity-simple finite paths."""
    adj = [[] for _ in graph.finish]
    for u, v, _, cost, _ in graph.edges:
        adj[u].append((v, cost))
    cycles, stops = [], []

    def loop(v, path, total):
        for u, c in adj[v]:
            if u == path[0]:
                cycles.append((total+c)/len(path))
            elif u not in path:
                loop(u, path+[u], total+c)

    def walk(v, seen, total):
        length = len(seen)-1
        if length % 2:
            stops.append((total + graph.finish[v])/length)
        for u, c in adj[v]:
            entry = (u, (length+1) % 2)
            if entry not in seen:
                walk(u, seen | {entry}, total+c)

    for vertex in range(len(adj)):
        loop(vertex, [vertex], Q(0))
    walk(0, {(0, 0)}, Q(0))
    return max(cycles, default=None), max(stops+cycles)


def lp_gap(left, right, word):
    ids = [i+1 for i in word]
    return left.solve(ids)['costs'][0]-right.solve(ids)['costs'][0]


class RateTests(unittest.TestCase):
    def test_arbitrary_reachable_graphs(self):
        rnd = Random(782)
        for _ in range(64):
            n = rnd.randrange(2, 6)
            edges = []
            for i in range(n):
                for j in range(1, n):
                    if i != j and (i == 0 or rnd.randrange(2)):
                        w = Q(rnd.randrange(-9, 10), rnd.randrange(1, 6))
                        edges.append((i, j, j, w, w))
            graph = Graph(edges, [None]+[Q(rnd.randrange(-4, 5), 3) for _ in range(n-1)])
            rates = extrema(graph, 3)
            self.assertEqual(rates, direct(graph))
            witness = period(graph, rates[0])
            if rates[0] is None:
                self.assertIsNone(witness)
            else:
                stem, loop = witness
                costs = {(x, y): c for x, y, _, c, _ in edges}
                self.assertEqual(stem[-1], loop[-1])
                self.assertTrue(all(e in costs for e in zip((0,)+stem, stem)))
                self.assertEqual(sum(costs[x, y] for x, y in zip(loop[-1:]+loop, loop)),
                                 len(loop)*rates[0])

    def test_two_alternating_examples(self):
        for name in ('transient', 'drift'):
            a, b = demo(name)
            for n in (1, 3, 5, 7):
                for first in (0, 1):
                    w = [(first+i) % 2 for i in range(n)]
                    if name == 'transient':
                        exact = 4 if first == 0 and n >= 3 else 0
                    else:
                        exact = max(0, n-(1 if first else Q(5, 3)))
                    self.assertEqual(lp_gap(a, b, w), exact)
            for order in (1, 2, 3, 4, 6):
                for method in ('dual', 'residual', 'both'):
                    result = compare(a, b, order, method)
                    if name == 'transient':
                        self.assertEqual(result['asymptotic'], (0, 0))
                        self.assertEqual(result['uniform'], (Q(4, 3), Q(4, 3)))
                    else:
                        for key in ('uniform', 'asymptotic'):
                            lo, hi = result[key]
                            self.assertLessEqual(lo, 1)
                            self.assertLessEqual(1, hi)
                            self.assertLessEqual(hi-lo, Q(1, order))

    def test_independent_polytope_lps(self):
        a = gate([[(0, 2), (2, 0), (1, 2)], [(1, 0), (0, 1)],
                  [(1, 3), (2, 4)]], [1, Q(3, 2)], Q(1, 2))
        b = gate([[(0, 1), (2, 2)], [(1, 0), (3, 0)],
                  [(0, 2), (1, 3), (0, 4)]], [Q(4, 3), 1], Q(2, 3))
        cases = []
        for length in (1, 3):
            for w in product(range(3), repeat=length):
                if all(i != j for i, j in zip(w, w[1:])):
                    cases.append((w, lp_gap(a, b, w)))
        for n in (1, 2, 3):
            x, y = Mesh(a, n), Mesh(b, n)
            for method in ('dual', 'residual'):
                for l, r, sign in [(x, y, 1), (y, x, -1)]:
                    g = build(l, r, method, max_states=2000)
                    for word, expected in cases:
                        low, high = g.price(word)
                        self.assertLessEqual(low, sign*expected)
                        self.assertGreaterEqual(high, sign*expected)
                        if method == 'dual' and len(word) == 1:
                            self.assertEqual(low, high)

    def test_irrational_target(self):
        g = build(Mesh(rotation('P'), 3), Mesh(rotation('Q'), 3), 'dual')
        self.assertEqual((len(g.finish), len(g.edges)), (89, 1744))
        self.assertEqual(extrema(g, 3), (28, 28))
        self.assertEqual(extrema(g, 4), (Q(277, 9), Q(277, 9)))
        stem, loop = period(g, 28)
        stream = stem+loop*2
        self.assertTrue(loop and all(i != j for i, j in zip(stream, stream[1:])))

    def test_one_opening(self):
        a = gate([[(1,), (2,)]], [1])
        b = gate([[(3,), (4,)]], [1], 2)
        result = compare(a, b, 3, 'both')
        self.assertIsNone(result['asymptotic'])
        self.assertEqual(result['uniform'], (7, 7))
        with self.assertRaises(ValueError):
            compare(a, b, 1, max_states=1)

    def test_a_priori_order(self):
        for method in ('dual', 'residual', 'both'):
            self.assertEqual(order_for(*demo('transient'), '1/1000', method), 1)
            n = order_for(*demo('drift'), '2/11', method)
            self.assertEqual(n, 6)
            lo, hi = compare(*demo('drift'), n, method)['uniform']
            self.assertLessEqual(hi-lo, Q(2, 11))


if __name__ == '__main__':
    unittest.main()
