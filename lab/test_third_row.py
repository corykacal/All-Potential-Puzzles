"""Verify the two projective planes, the square obstruction and small torsion."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from . import third_row as model
else:
    import third_row as model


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


if __name__ == "__main__":
    unittest.main()
