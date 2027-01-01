"""Verify the two projective planes, the square obstruction and small torsion."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from . import third_row as model
    from . import turn_orders as turns
else:
    import third_row as model
    import turn_orders as turns


def diagonal(faces):
    """Integral boundary factors by unit elimination with one last pivot."""
    edges = sorted({e for f in faces for e in combinations(f, 2)})
    rows = [[sum((-1)**i for i, pair in enumerate(combinations(f, 2)) if pair == e)
             for f in faces] for e in edges]
    result = []
    while rows and rows[0]:
        pivot = min((abs(x), i, j) for i, row in enumerate(rows)
                    for j, x in enumerate(row) if x)
        value, i, j = pivot
        row = rows.pop(i)
        if value > 1 and len(row) > 1:
            raise AssertionError("requires another Smith reduction")
        for r in rows:
            if r[j] % value:
                raise AssertionError("nondivisible pivot")
            factor = r[j] // row[j]
            for k, v in enumerate(row):
                r[k] -= v * factor
            r.pop(j)
        result.append(value)
    return len(edges), result


class ThirdRow(unittest.TestCase):
    def test_surfaces(self):
        for n, marked in [(6, "01 04 15 34 35"), (8, "24 26 35 36 45")]:
            faces = model.projective_plane(n)
            self.assertEqual(Counter(map(len, faces)), {1: n, 2: 3*n-3, 3: 2*n-2})
            triples = [t for t in faces if len(t) == 3]
            self.assertEqual(diagonal(triples), (3*n-3, [1]*(2*n-3)+[2]))
            reached = {0}
            while reached != set(range(n)):
                more = {x for t in triples if reached.intersection(t) for x in t}
                self.assertTrue(more - reached)
                reached.update(more)
            for i in range(n):
                neighbors = {j for j in range(n) if tuple(sorted((i, j))) in faces}
                link = {tuple(x for x in t if x != i) for t in triples if i in t}
                self.assertEqual(Counter(x for e in link for x in e),
                                 dict.fromkeys(neighbors, 2))
                reached = {min(neighbors)}
                while reached != neighbors:
                    more = {x for e in link if reached.intersection(e) for x in e}
                    self.assertTrue(more - reached)
                    reached.update(more)
            support = {tuple(map(int, word)) for word in marked.split()}
            self.assertTrue(support <= faces)
            for t in triples:
                self.assertEqual(len(support.intersection(combinations(t, 2))) % 2, 0)
            self.assertEqual(sum((a, b) in support and (b, c) in support
                                 for a, b, c in triples) % 2, 1)

    def test_obstruction(self):
        self.assertEqual(model.census(6), (16, 1, {10: 1}))
        self.assertEqual(model.census(7), (54, 5, {10: 6, 12: 40, 14: 13}))
        bad = next(b for b in model.odd_triples(6) if list(model.witnesses(6, b)))
        cycle = next(model.witnesses(6, bad))
        self.assertTrue(model.colorable(bad, cycle, 5))

    def test_extremal_torsion(self):
        for d, count, words in [
            (3, 24, "013 014 015 123 124 126 025 026 027 036 047 156 237 245 346 347 456"),
            (4, 26, "013 016 037 056 057 134 146 236 237 245 246 257 345 356 "
                    "012 024 047 127 147")]:
            faces = [tuple(map(int, word)) for word in words.split()]
            self.assertEqual(len(faces), count-7)
            self.assertEqual(diagonal(faces), (count, [1]*(count-8)+[d]))
            all_faces = turns.supports(turns.ROWS[d])
            self.assertEqual(all_faces, {s for t in faces for k in (1, 2, 3)
                                         for s in combinations(t, k)})
            bad = turns.forbidden(all_faces)
            self.assertEqual(len(bad), {3: 23, 4: 27}[d])
            self.assertFalse(model.colorable(bad, all_faces, 4))
            self.assertTrue(model.colorable(bad, all_faces, 5))
            self.assertEqual(turns.presentation(sorted(faces)), (d, d-1))

    def test_same_loop(self):
        low, a, b, high = [turns.supports(turns.settings(i, j))
                           for i, j in [(0, 0), (1, 0), (0, 1), (1, 1)]]
        self.assertEqual(a, turns.supports(turns.ROWS[3]))
        self.assertEqual({tuple(sorted(turns.PERMUTATION[i] for i in s)) for s in b},
                         turns.supports(turns.ROWS[4]))
        self.assertEqual(low, a & b)
        self.assertTrue(a | b <= high)
        self.assertTrue({(0, 2), (2, 3), (0, 3)} <= low)
        self.assertNotIn((0, 2, 3), high)
        for k, space in [(3, a), (4, b)]:
            self.assertEqual(turns.presentation(sorted(s for s in space if len(s) == 3)),
                             (k, k-1))
        # At the low setting, an integral cocycle evaluates to one.
        def mark(i, j):
            return int((i, j) in {(0, 2), (0, 7)})

        for i, j, k in [s for s in low if len(s) == 3]:
            self.assertEqual(mark(i, j) + mark(j, k), mark(i, k))
        self.assertEqual(mark(0, 2) + mark(2, 3) - mark(0, 3), 1)
        # Both coprime powers contract at the high setting by inclusion.
        with self.assertRaises(ValueError):
            turns.presentation([], (0, 2))


if __name__ == "__main__":
    unittest.main()
