"""Checks for research/spaces/seven_excess.md. Plain Python, a few seconds."""
from collections import Counter
from itertools import combinations
from math import comb
import unittest

if __package__:
    from . import order_seven, seven_patches as model
    from .test_third_row import diagonal
    from .turn_orders import presentation
else:
    import order_seven
    import seven_patches as model
    from test_third_row import diagonal
    from turn_orders import presentation


def dependence(faces):
    """Coefficients modulo seven, all nonzero, whose boundary vanishes modulo seven."""
    edges = sorted({tuple(sorted(e)) for t in faces for e in combinations(t, 2)})
    rows = [[0]*len(faces) for _ in edges]
    for j, (a, b, c) in enumerate(faces):
        for p, q in ((a, b), (b, c), (c, a)):
            rows[edges.index((min(p, q), max(p, q)))][j] += 1 if p < q else -1
    pivots, r = [], 0
    for c in range(len(faces)):
        k = next((i for i in range(r, len(rows)) if rows[i][c] % 7), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        inverse = pow(rows[r][c], 5, 7)
        rows[r] = [x*inverse % 7 for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [(x-rows[i][c]*y) % 7 for x, y in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(len(faces)) if c not in pivots]
    return free, [(-rows[pivots.index(c)][free[0]]) % 7 if c in pivots else 1
                  for c in range(len(faces))] if len(free) == 1 else None


class SevenPatches(unittest.TestCase):
    def test_flows_are_four_paths(self):
        seen = list(model.flows())
        self.assertEqual(len(seen), 10*24*2)
        for flow, costs in seen:
            self.assertEqual(costs, (1,)*7)
            degree = Counter(v for e in flow for v in e)
            hubs = sorted(v for v in degree if degree[v] == 4)
            self.assertEqual(sorted(degree.values()), [2, 2, 2, 4, 4])
            self.assertIn(tuple(hubs), flow)
            out = []
            for v in range(5):
                if v != hubs[0]:
                    e = tuple(sorted((hubs[0], v)))
                    out.append(flow[e] if hubs[0] < v else model.minus(flow[e]))
            self.assertIn(sorted(out), (sorted(model.ROWS),
                                        sorted(map(model.minus, model.ROWS))))

    def test_capacity_bound(self):
        """The bound used by hand, and that the search meets it exactly."""
        for name, needed in (("S", (2, 2, 2)), ("P", (2, 2, 1))):
            flow = model.CASES[name]
            for c, i in enumerate(needed):
                rim = sum(abs(row[c]) for row in flow.values())
                labels = {v for e, row in flow.items() if row[c] for v in e}
                chords = [e for e in combinations(sorted(labels), 2) if e not in flow]
                def room(k):
                    return k*len(labels)+comb(k, 2)+len(chords)-(rim-3+3*k)
                self.assertEqual(next(k for k in range(9) if room(k) >= 0), i)
                self.assertEqual(model.least(flow, c)[0], rim+2*i-2)

    def test_no_support_with_25(self):
        for flow in model.CASES.values():
            self.assertEqual(list(model.supports(flow, 25, 9)), [])
            self.assertEqual(list(model.supports(flow, 25, 10)), [])

    def test_27_needs_eleven_vertices(self):
        for flow in model.CASES.values():
            self.assertEqual(list(model.supports(flow, 27, 10)), [])

    def test_witness(self):
        patches = model.witness()
        faces = [t for patch in patches for t in patch]
        self.assertEqual(model.counts(faces), (11, 37, 27))
        self.assertEqual(len(set(map(frozenset, faces))), 27)
        degree = Counter(tuple(sorted(e)) for t in faces for e in combinations(t, 2))
        self.assertEqual(Counter(degree.values()), Counter({2: 30, 3: 7}))
        triangles = [tuple(sorted(t)) for t in faces]
        self.assertEqual(diagonal(triangles), (37, [1]*26+[7]))
        for loop in ((0, 2, 1, 0), (0, 3, 1, 0), (0, 4, 1, 0)):
            order, value = presentation(triangles, loop)
            self.assertEqual(order, 7)
            self.assertNotEqual(value % 7, 0)
        free, coefficients = dependence(faces)
        self.assertEqual(len(free), 1)
        self.assertNotIn(0, coefficients)

    def test_search_finds_the_known_support(self):
        """The same search meets the 25-triangle support of order_seven.py."""
        known = order_seven.triangles()
        flow = {}
        for color, patch in enumerate(known):
            sides = Counter()
            for a, b, c in patch:
                for p, q in ((a, b), (b, c), (c, a)):
                    sides[min(p, q), max(p, q)] += 1 if p < q else -1
            for e, x in sides.items():
                if x:
                    flow.setdefault(e, [0, 0, 0])[color] = x
        self.assertEqual(len(flow), 9)
        target = frozenset(frozenset(t) for patch in known for t in patch)
        met = set()
        lists = [model.patches(flow, c, len(known[c]), 9, base=7) for c in range(3)]
        for a, _ in lists[0]:
            used = {frozenset(e) for t in a for e in combinations(t, 2)}
            used -= {frozenset(e) for e in flow}
            for eb, b in model.relabelled(lists[1], 9, base=7):
                eb = set(map(frozenset, eb))
                if used & eb:
                    continue
                for ec, c in model.relabelled(lists[2], 9, base=7):
                    if not (used | eb) & set(map(frozenset, ec)):
                        met.add(frozenset(map(frozenset, a+b+c)))
        self.assertIn(target, met)

    def test_loose_edge(self):
        """Counts (9, 34, 25) do occur when an edge may lie in no triangle."""
        faces = [t for patch in order_seven.triangles() for t in patch]
        self.assertEqual(model.counts(faces), (9, 33, 25))
        self.assertEqual(comb(9, 2)-33, 3)


if __name__ == "__main__":
    unittest.main()
