"""Independent checks of circulation enumeration and constructed triangle boundaries."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from . import branch_flows as bf
else:
    import branch_flows as bf


def modular_nullity(faces, p):
    pivots = {}
    for a, b, c in faces:
        col = {(a, b): 1, (b, c): 1, (a, c): p-1}
        while col:
            key = min(col)
            if key not in pivots:
                inv = pow(col[key], -1, p)
                pivots[key] = {i: v*inv % p for i, v in col.items()}
                break
            x = col[key]
            for i, value in pivots[key].items():
                col[i] = (col.get(i, 0) - x*value) % p
                if not col[i]:
                    del col[i]
    return len(faces)-len(pivots)


class BranchFlows(unittest.TestCase):
    def test_exponents(self):
        self.assertEqual(bf.odd_exponent(((3, 0), (0, 3))), 3)
        self.assertEqual(bf.odd_exponent(((3, 0), (1, 3))), 9)
        self.assertEqual(bf.odd_exponent(((3, 0), (1, 3), (0, 5))), 1)
        self.assertEqual(bf.odd_exponent(((3, 0), (1, 0))), 0)
        self.assertEqual(bf.odd_exponent(((4, 0), (0, 10))), 5)
        self.assertEqual([sorted(bf.census(s)) for s in range(9)],
                         [[], [], [], [3], [3], [3], [3, 5], [3, 5, 7], [3, 5, 7]])

    def inspect(self, flow, cost, prime):
        patches = bf.triangulate(flow)
        faces = [tuple(sorted(t)) for patch in patches for t in patch]
        self.assertEqual(len(faces), len(set(faces)))
        counts = Counter(e for t in faces for e in combinations(t, 2))
        self.assertEqual(sum(max(0, n-2) for n in counts.values()), cost)
        for edge in counts:
            self.assertEqual(counts[edge], sum(map(abs, flow[edge])) if edge in flow else 2)
        for j, patch in enumerate(patches):
            boundary = Counter()
            for a, b, c in patch:
                for x, y in ((a, b), (b, c), (c, a)):
                    boundary[min(x, y), max(x, y)] += 1 if x < y else -1
            self.assertEqual(boundary, Counter({e: v[j] for e, v in flow.items()}))
        for p in (2, 3, 5, 7, 11):
            self.assertEqual(modular_nullity(faces, p), int(p == prime))

    def test_attainment(self):
        for s, p in [(3, 3), (6, 5), (7, 7)]:
            self.inspect(bf.flow_example(s, p), s, p)
        # Two disconnected groups of arcs in one column, including repeats.
        self.inspect({(0, 1): (3,), (1, 2): (3,), (0, 2): (-3,),
                      (3, 4): (-6,), (4, 5): (-6,), (3, 5): (6,)}, 15, 3)
        with self.assertRaises(ValueError):
            bf.triangulate({(0, 1): (3,)})


if __name__ == '__main__':
    unittest.main()
