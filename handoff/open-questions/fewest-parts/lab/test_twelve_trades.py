"""Sixteen twelve-label boards with identical pair data and all twelve ranks.

See research/spaces/twelve_trades.md. Plain python3, no packages.
Everything is recomputed from the triangle lists below. Labels are written in
base 36, so a is ten and b is eleven.
"""

from collections import Counter
from itertools import combinations, product
import unittest

TWELVE = (12, """
017 01b 023 02a 046 04a 058 069 08b 124 136 13a 189 19a
239 247 26a 28b 348 349 35b 368 37b 457 46b 48a 567 5ab""", (
    ("037 059 35a 79a", "035 079 37a 59a"),
    ("156 178 258 267", "158 167 256 278"),
    ("12b 145 259 49b", "125 14b 29b 459"),
    ("68a 69b 789 7ab", "689 6ab 78a 79b")), (1, 2, 3, 5))

# The two known boards, used to test the program itself.
NINE = (9, "012 018 023 034 045 056 067 078 134 146 157 158 248 268 368 467", (
    ("235 247 378 458", "237 245 358 478"),
    ("127 136 256 357", "126 137 257 356")), None)
TEN = (10, "019 056 067 123 134 147 159 167 168 248 257 268 279 369 378 379 469 489", (
    ("012 089 158 259", "018 029 125 589"),
    ("038 047 345 578", "034 078 358 457"),
    ("023 045 246 356", "024 035 236 456")), (1, 2, 3))


def triples(text):
    return {tuple(int(x, 36) for x in word) for word in text.split()}


def corners(case):
    """Yield every setting with its set of triangles."""
    core, trades = triples(case[1]), [(triples(a), triples(b)) for a, b in case[2]]
    for bits in product((0, 1), repeat=len(trades)):
        yield bits, core.union(*(trade[b] for trade, b in zip(trades, bits)))


def pairs(faces):
    return Counter(e for t in faces for e in combinations(t, 2))


class Sets:
    """Union-find in which each element also carries a sign relative to its root."""

    def __init__(self, items):
        self.up = {x: (x, 1) for x in items}
        self.odd = False

    def find(self, x):
        sign = 1
        while self.up[x][0] != x:
            x, s = self.up[x]
            sign *= s
        return x, sign

    def join(self, x, y, sign=1):
        (a, s), (b, t) = self.find(x), self.find(y)
        if a == b:
            self.odd |= s*t != sign
        else:
            self.up[a] = (b, s*t*sign)

    def roots(self):
        return {self.find(x)[0] for x in self.up}


def resolve(n, faces):
    """Split each vertex by its link. Return the surface, its copies and two tests."""
    corner = Sets((v, w) for v in range(n) for w in range(n) if v != w)
    sheet, side = Sets(faces), {}
    for t in sorted(faces):
        for i in range(3):
            v, (a, b) = t[i], t[:i] + t[i+1:]
            corner.join((v, a), (v, b))
            here = (-1)**i                      # sign of edge ab in the boundary of t
            if (a, b) in side:
                other, there = side[a, b]
                sheet.join(t, other, -here*there)
            else:
                side[a, b] = (t, here)
    copies = [len({corner.find((v, w))[0] for w in range(n) if w != v}) for v in range(n)]
    name = {r: k for k, r in enumerate(sorted(corner.roots()))}
    split = [tuple(name[corner.find((v, next(w for w in t if w != v)))[0]] for v in t) for t in sorted(faces)]
    return split, copies, len(sheet.roots()) == 1, not sheet.odd


def invariant_factors(rows):
    """Nonzero invariant factors of an integer matrix, by row and column operations."""
    rows, out = [dict(r) for r in rows if r], []
    while rows:
        k, j = min(((i, j) for i, r in enumerate(rows) for j in r), key=lambda p: abs(rows[p[0]][p[1]]))
        row = rows.pop(k)
        p, clean = row[j], True
        for r in rows:
            if j in r:
                q = r[j] // p
                for c, x in row.items():
                    r[c] = r.get(c, 0) - q*x
                    if not r[c]:
                        del r[c]
                clean &= j not in r
        if clean and all(x % p == 0 for x in row.values()):
            bad = next((r for r in rows if any(x % p for x in r.values())), None)
            if bad is None:
                out.append(abs(p))
            else:                               # force divisibility of later factors
                for c, x in bad.items():
                    row[c] = row.get(c, 0) + x
                rows.append({c: x for c, x in row.items() if x})
        elif clean:                             # column operations on the pivot row
            new = {c: x % p for c, x in row.items() if c != j and x % p}
            new[j] = p
            rows.append(new)
        else:
            rows.append(row)
        rows = [r for r in rows if r]
    return out


def homology(faces):
    """Betti numbers and torsion of a complex given by ordered distinct labels."""
    edges = sorted({e for t in faces for e in combinations(t, 2)})
    points = sorted({v for e in edges for v in e})
    at = {e: i for i, e in enumerate(edges)}
    one = invariant_factors([{a: -1, b: 1} for a, b in edges])
    two = invariant_factors([{at[b, c]: 1, at[a, c]: -1, at[a, b]: 1} for a, b, c in faces])
    return (len(points) - len(one), len(edges) - len(one) - len(two), len(faces) - len(two),
            [x for x in two if x > 1])


def cup_rank(n, faces):
    """Maximum number of counters: rank mod two of the hit pairing on all markings."""
    at = {e: i for i, e in enumerate(combinations(range(n), 2))}
    pivots = {}
    for t in faces:
        row = sum(1 << at[e] for e in combinations(t, 2))
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    markings = []
    for i in range(len(at)):
        if i not in pivots:
            x = 1 << i
            for j in sorted(pivots):
                if bin(x & pivots[j]).count("1") % 2:
                    x |= 1 << j
            markings.append(x)
    hits = [sum(((sum(1 for a, b, c in faces if r >> at[a, b] & 1 and s >> at[b, c] & 1)) & 1) << j
                for j, s in enumerate(markings)) for r in markings]
    rank = 0
    while hits:
        row = hits.pop()
        if row:
            rank += 1
            low = row & -row
            hits = [h ^ row if h & low else h for h in hits]
    return rank, len(markings)


class TwelveTrades(unittest.TestCase):
    def check(self, case):
        n, core, trades, weights = case
        top = (n-3)*(n-4)//6
        full = Counter({e: 2 for e in combinations(range(n), 2)})
        lists = [triples(core)] + [triples(side) for trade in trades for side in trade]
        self.assertEqual(sum(map(len, lists)), len(set.union(*lists)))
        self.assertTrue(all(len(x) == 4 for x in lists[1:]))
        for a, b in trades:
            self.assertEqual(pairs(triples(a)), pairs(triples(b)))
        seen = {}
        for bits, faces in corners(case):
            self.assertEqual(len(faces), n*(n-1)//3)
            self.assertTrue(all(0 <= a < b < c < n for a, b, c in faces))
            self.assertEqual(pairs(faces), full)
            surface, copies, connected, orientable = resolve(n, faces)
            self.assertTrue(connected)
            self.assertFalse(orientable)
            rank = top - sum(copies) + n
            # The surface itself: each edge twice, one cycle per link, right homology.
            self.assertEqual(set(pairs(surface).values()), {2})
            self.assertEqual(homology(surface), (1, rank - 1, 0, [2]))
            # The board: integral homology and the counter game.
            self.assertEqual(homology(faces), (1, top - 1, 0, [2]))
            self.assertEqual(cup_rank(n, faces), (rank, top + n - 1))
            if weights:
                self.assertEqual(rank, 1 + sum(w for w, b in zip(weights, bits) if b))
            seen[bits] = rank
        return seen

    def test_nine(self):
        self.assertEqual(self.check(NINE), {(0, 0): 4, (0, 1): 5, (1, 0): 1, (1, 1): 3})

    def test_ten(self):
        self.assertEqual(set(self.check(TEN).values()), set(range(1, 8)))

    def test_twelve(self):
        ranks = self.check(TWELVE)
        self.assertEqual(len(ranks), 16)
        self.assertEqual(set(ranks.values()), set(range(1, 13)))


if __name__ == "__main__":
    unittest.main()
