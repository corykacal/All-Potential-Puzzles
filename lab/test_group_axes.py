"""Independent checks of incidences, disk boundaries and marked paths."""
from fractions import Fraction as F
from itertools import combinations, pairwise, product
from math import lcm
import unittest

if __package__:
    from .group_axes import compile_group
else:
    from group_axes import compile_group


def check_supports(kit):
    """Every proper incidence, all maximal chains, and every forbidden pair."""
    n = kit.model.n
    allowed = {frozenset((v, e)) for e, ends in kit.ends.items() for v in ends}
    triangles = []
    for face, cycle in kit.boundaries.items():
        if len(set(cycle)) != len(cycle) or len(cycle) < 2:
            raise AssertionError('Repeated edge in a single cell')
        corners = set()
        for prev, edge in zip(cycle[-1:]+cycle[:-1], cycle):
            corners.update(kit.ends[edge])
            if not set(kit.ends[prev]) & set(kit.ends[edge]):
                raise AssertionError('Disconnected boundary')
            allowed.add(frozenset((edge, face)))
            for v in kit.ends[edge]:
                allowed.add(frozenset((v, face)))
                triangles.append((v, edge, face))
        if len(corners) != len(cycle):
            raise AssertionError('Boundary is not embedded')

    tests = []
    for row, base, cap, gap in zip(kit.model.rows, kit.model.offsets,
                                    kit.caps[1:], kit.radius[1:], strict=True):
        d = lcm(*(x.denominator for x in row))
        assert gap == F(1, d) and cap == base+2+gap
        weights = [int(x*d) for x in row]
        assert 0 <= min(weights) <= max(weights) <= d
        tests.append((weights, d))
    for i, j in combinations(range(n), 2):
        if all(w[i]+w[j] <= d for w, d in tests) != (frozenset((i, j)) in allowed):
            raise AssertionError((i, j, 'pair'))
    for a, b, c in triangles:
        if any(w[a]+w[b]+w[c] > d for w, d in tests):
            raise AssertionError((a, b, c, 'triangle'))


def read_words(kit):
    """Read the outer walk from each private ring, cancelling the tree and digon."""
    gen = kit.generators
    base = kit.ends[gen[0]]
    between = {e for e, ends in kit.ends.items() if ends == base}
    by_rim = {}
    rings = []
    for cycle in kit.boundaries.values():
        outer = set(cycle) & between
        if not outer:
            rings.append(cycle)
        elif len(outer) == 1:
            (rim,) = [e for e in cycle if set(kit.ends[e]).isdisjoint(base)]
            by_rim[rim], = outer
        else:
            assert len(cycle) == 2 and gen[0] in outer
    return [tuple((-1)**i*gen.index(by_rim[r]) for i, r in enumerate(ring)
                  if by_rim[r] in gen[1:]) for ring in rings]


class GroupAxes(unittest.TestCase):
    def check(self, n, words):
        for linear in (False, True):
            kit = compile_group(n, words, linear=linear)
            rels = [tuple(w) for w in words if w]
            self.assertEqual(kit.model.n, n+5+8*sum(map(len, rels))+9*len(rels))
            self.assertEqual(len(kit.caps), 11 if linear else 9)
            check_supports(kit)
            self.assertEqual(read_words(kit), rels)

    def test_small(self):
        self.check(0, [])
        self.check(3, [[]])
        for length in (1, 2, 3):
            for word in product((1, 2, -1, -2), repeat=length):
                self.check(2, [word])

    def test_crossing_disks(self):
        self.check(4, [[1, 2, -3], [-1, -1], [2, 2, 2], [-3, 2], [1], []])
        with self.assertRaises(ValueError):
            compile_group(1, [[0]])
        with self.assertRaises(ValueError):
            compile_group(1, [[-2]])

    def test_commutator(self):
        word = [1, 2, -1, -2]
        self.check(2, [word])
        for linear, den, cells in ((False, 1021, 1496), (True, 25, 1736)):
            kit = compile_group(2, [word], linear=linear)
            self.assertEqual(min(kit.radius), F(1, den))
            self.assertEqual(sum(1 for _ in kit.model.cells()), cells)
            trace = kit.loop(word)
            self.assertEqual(len(trace), 17)
            self.assertEqual(kit.loop([-x for x in reversed(word)]), trace[::-1])
            for a, b in pairwise(trace):
                price = kit.model.caps(1, [w[a]+w[b] for w in kit.model.rows])
                self.assertTrue(all(v+d <= c for v, d, c in
                                    zip(price, kit.radius, kit.caps, strict=True)))

    def test_physical(self):
        kit = compile_group(1, [[1]])
        a, b, c = kit.loop([1])[:3]
        self.assertEqual(kit.sample((a, b), 1), kit.sample((b, c), 0))
        path = kit.sample((a, b), F(1, 3))
        self.assertTrue(kit.model.contains(path))
        self.assertTrue(all(v+d <= c for v, d, c in
                            zip(kit.model.bill(path), kit.radius, kit.caps, strict=True)))
        with self.assertRaises(ValueError):
            kit.sample((a, c), F(1, 2))


if __name__ == '__main__':
    unittest.main()
