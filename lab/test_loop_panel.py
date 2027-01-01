"""Independent checks for the partial-order requests on fixed common loops."""
from itertools import combinations, pairwise, product
import unittest

if __package__:
    from .loop_panel import panel, ranks, positive_triples, short_possible
    from .test_loop_space import first_betti
    from .filtration import below
else:
    from loop_panel import panel, ranks, positive_triples, short_possible
    from test_loop_space import first_betti
    from filtration import below


def works(labels, edges):
    # A shared upper setting would trivialize a required word.
    return all(not all(below(labels[v], top) for v in e)
               for e in edges for top in labels)


class LoopPanel(unittest.TestCase):
    def test_all_small_requests(self):
        options = [(0, 1), (1, 2), (0, 2), (0, 1, 2)]
        for mask in range(16):
            edges = [e for i, e in enumerate(options) if mask >> i & 1]
            settings = ranks(3, edges)
            self.assertTrue(works(settings, edges))
            d = len(settings[0])
            if d:
                # Any smaller panel could be padded to d-1.
                self.assertFalse(any(works(t, edges)
                                     for t in product(product(range(2), repeat=d-1), repeat=3)))
        for n, cost in [(4, 4), (6, 4), (7, 5)]:
            self.assertEqual(len(ranks(n, combinations(range(n), 2))[0]), cost)
        with self.assertRaises(ValueError):
            ranks(2, [(1,)])
        with self.assertRaises(ValueError):
            panel(2, [(0, 2)])

    def test_identities(self):
        self.assertTrue(short_possible([(1, 2), (2, 2), (3,)], 1))
        self.assertFalse(short_possible([(1, 2), (2, 3), (3,)], 1))
        with self.assertRaises(ValueError):
            short_possible([(1, 2, 1)], 1)
        # Evaluate in a noncommutative group. Prefix definitions must admit a
        # unique extension, and only the final word can fail.
        def mul(p, q):
            return tuple(p[x] for x in q)

        identity = (0, 1, 2)
        for w in [(), (1,), (1, -1), (2, 2, 2), (1, 2, -1, -2),
                  (1, 2, -1, -2, 2, 1, -2, -1)]:
            n, words = positive_triples(2, [w])
            self.assertTrue(all(len(s) <= 3 for s in words))
            values = {1: (1, 0, 2), 2: (1, 2, 0)}

            def inv(g):
                return tuple(g.index(i) for i in identity)

            def evaluate(s):
                out = identity
                for i in s:
                    out = mul(out, values[i] if i > 0 else inv(values[-i]))
                return out

            values.update({3: inv(values[1]), 4: inv(values[2])})
            for j in range(5, n+1, 2):
                values[j] = evaluate(words[j-2][:2])
                values[j+1] = inv(values[j])
            self.assertEqual(all(evaluate(s) == identity for s in words),
                             evaluate(w) == identity)

    def test_fixed_housing(self):
        for edges, d, stages in [([(0, 1, 2)], 2, 1442),
                                 (list(combinations(range(3), 2)), 3, 2380)]:
            q, experiment = panel(3, edges)
            self.assertEqual((len(experiment.radius), experiment.model.n), (11+d, stages))
            self.assertEqual(len({x[:-d] for x in experiment.caps.values()}), 1)
            for i in range(d):
                self.assertEqual(len({x[-d+i] for x in experiment.caps.values()}), 2)
            for g in experiment.caps:
                self.assertEqual(first_betti(experiment.grades, g, 2), 3-q.count(g))
            for a, b in pairwise(experiment.loop([1, 2, 3])):
                price = experiment.model.caps(1, [v[a]+v[b] for v in experiment.model.rows])
                self.assertTrue(all(below(price, cap) for cap in experiment.caps.values()))


if __name__ == '__main__':
    unittest.main()
