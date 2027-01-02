"""Check the two-row formula against direct ranks and replay the gluings."""
from collections import Counter
from itertools import combinations
from math import ceil, sqrt
from random import Random
import unittest

if __package__:
    from . import two_rows
else:
    import two_rows


def members(face):
    return [1 << i for i in range(face.bit_length()) if face >> i & 1]


def affordable(costs, caps):
    result = set()
    for face in range(1, 1 << len(costs)):
        used = [c for i, c in enumerate(costs) if face >> i & 1]
        if all(sum(row) <= cap for row, cap in zip(zip(*used), caps)):
            result.add(face)
    return result


def direct(n, faces, p):
    """Sparse elimination of oriented boundaries over a prime field."""
    dims = [0]*n
    pivots = {}
    for face in sorted(faces):
        k = face.bit_count()-1
        dims[k] += 1
        if not k:
            continue
        col = {face ^ bit: (-1)**i for i, bit in enumerate(members(face))}
        while col:
            key = max(col)
            if key not in pivots:
                pivots[key] = col
                dims[k] -= 1
                dims[k-1] -= 1
                break
            base = pivots[key]
            scale = col[key]*pow(base[key], -1, p)
            for t, value in base.items():
                remainder = (col.get(t, 0) - scale*value) % p
                if remainder:
                    col[t] = remainder
                else:
                    col.pop(t, None)
    return tuple(dims)


def shifted(n):
    """All left-shifted complexes with exactly n visible vertices."""
    def visit(face, chosen):
        if face == 1 << n:
            yield frozenset(chosen)
            return
        if face.bit_count() > 1:
            yield from visit(face+1, chosen)
            for i in range(n):
                if (face >> i) & 1:
                    if face ^ (1 << i) not in chosen:
                        return
                    if i and not ((face >> (i-1)) & 1) and face - (1 << (i-1)) not in chosen:
                        return
        chosen.add(face)
        yield from visit(face+1, chosen)
        chosen.remove(face)

    yield from visit(1, set())


class TwoRows(unittest.TestCase):
    def replay(self, n, faces):
        seen = {0}
        cells = Counter()
        for low, top in two_rows.blocks(faces):
            self.assertNotIn(low, seen)
            self.assertTrue(all(low ^ bit in seen for bit in members(low)))
            if top:
                self.assertNotIn(top, seen)
                self.assertEqual(low & top, low)
                self.assertEqual(top.bit_count(), low.bit_count()+1)
                self.assertTrue(all(top ^ bit in seen | {low} for bit in members(top)))
                seen.add(top)
            else:
                cells[low.bit_count()-1] += 1
                if low.bit_count() > 1:
                    # Enumerate the coordinatewise interval independently.
                    v = members(low)
                    interval = {sum(t) for t in combinations(members(low | low << 1), len(v))
                                if all(x <= y <= 2*x for x, y in zip(v, t))}
                    self.assertEqual(two_rows.sphere(low), interval)
                    self.assertTrue(interval <= seen | {low})
            seen.add(low)
        self.assertEqual(seen, faces | {0})
        expected = tuple(cells[k] for k in range(n))
        for p in (2, 3):
            self.assertEqual(direct(n, faces, p), expected)

    def test_shifted_intersections(self):
        n = 6
        left = list(shifted(n))
        self.assertEqual(len(left), 1054)
        reverse = [int(f"{i:0{n}b}"[::-1], 2) for i in range(1 << n)]
        right = [sum(1 << reverse[i] for i in c) for c in left]
        left = [sum(1 << i for i in c) for c in left]
        distinct = {a & b for a in left for b in right}
        self.assertEqual(len(distinct), 13183)
        for mask in distinct:
            self.replay(n, {i for i in range(1, 1 << n) if mask >> i & 1})

    def test_realize(self):
        for dims, ranks in [((), ()), ((), (0, 1, 3)), ((2,), (1,)),
                            ((1, 1, 2, 3), (0, 2, 4)), ((3, 4), (2, 0, 5, 7))]:
            costs, caps = two_rows.realize(dims, ranks)
            sizes = [1+max(dims, default=0)+len(dims),
                     *(2+ceil(2*sqrt(r)) if r else 1 for r in ranks)]
            owner = [i for i, size in enumerate(sizes) for _ in range(size)]
            self.assertEqual(len(owner), len(costs))
            for i, j in combinations(range(len(costs)), 2):
                if owner[i] != owner[j]:
                    self.assertTrue(any(a+b > c for a, b, c in zip(costs[i], costs[j], caps)))
            total = Counter({0: len(sizes), 1: sum(ranks)})
            total.update(dims)
            expected = tuple(total[i] for i in range(len(costs)))
            self.assertEqual(two_rows.betti(costs, caps), expected)
            for i, size in enumerate(sizes):
                group = [c for j, c in enumerate(costs) if owner[j] == i]
                counts = Counter({0: 1, 1: ranks[i-1] if i else 0})
                if i == 0:
                    counts.update(dims)
                target = tuple(counts[k] for k in range(size))
                faces = affordable(group, caps)
                for p in (2, 3):
                    self.assertEqual(direct(size, faces, p), target)
        with self.assertRaises(ValueError):
            two_rows.realize((0,), ())
        with self.assertRaises(ValueError):
            two_rows.realize((), (-1,))

    def test_graph_sizes(self):
        for r in range(1, 257):
            costs, (c, _) = two_rows.realize((), (r,))
            graph = costs[1:]
            self.assertEqual(len(graph), 2+ceil(2*sqrt(r)))
            edges = [(u, v) for u, v in combinations(range(len(graph)), 2)
                     if max(x+y for x, y in zip(graph[u], graph[v])) <= c]
            self.assertEqual(len(edges)+1-len(graph), r)
            reached = {0}
            while True:
                more = {w for e in edges if reached.intersection(e) for w in e}
                if more <= reached:
                    break
                reached.update(more)
            self.assertEqual(len(reached), len(graph))

    def test_examples(self):
        costs = [(i, 9-i) for i in range(1, 9)]
        for a, expected in [(9, (4,)), (14, (1, 7)), (15, (1, 2, 5)),
                            (20, (1, 0, 2, 5)), (36, (1,))]:
            self.assertEqual(two_rows.betti(costs, (a, a)), expected + (0,)*(8-len(expected)))
            self.replay(8, affordable(costs, (a, a)))
        self.assertEqual(two_rows.profile(costs, (15, 15)),
                         ((1, 8, 28, 24, 0, 0, 0, 0, 0), (1, 7, 21, 5, 0, 0, 0, 0, 0)))
        self.assertEqual(two_rows.betti([], (0, 0)), ())
        self.assertEqual(two_rows.betti([(5, 2)], (1, 3)), (0,))
        with self.assertRaises(ValueError):
            two_rows.betti([(1, 2, 3)], (1, 1, 1))
        with self.assertRaises(ValueError):
            two_rows.betti([(1, -1)], (1, 1))

    def test_arbitrary_orders(self):
        rng = Random(20270101)
        for _ in range(600):
            n = rng.randrange(1, 10)
            costs = [(rng.randrange(7), rng.randrange(7)) for _ in range(n)]
            caps = (rng.randrange(3*n+1), rng.randrange(3*n+1))
            faces = affordable(costs, caps)
            result = two_rows.betti(costs, caps)
            for p in (2, 3):
                self.assertEqual(result, direct(n, faces, p), (costs, caps))

    def test_torsion_control(self):
        # Board Two in research/spaces/atlas_cover.md and lab/test_winding.py.
        forbidden = "1234 1345 2456 1247 2457 3457 2346 1456 1467 3467".split()
        bad = [sum(1 << (int(v)-1) for v in f) for f in forbidden]
        faces = {s for s in range(1, 128) if all(t & s != t for t in bad)}
        self.assertEqual(len(faces), 95)
        self.assertEqual(direct(7, faces, 2)[2] - direct(7, faces, 3)[2], 1)


if __name__ == "__main__":
    unittest.main()
