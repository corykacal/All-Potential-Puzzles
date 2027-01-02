"""Exact finite certificates for research/spaces/plane_min.md. No solver needed."""
from collections import Counter, defaultdict
from itertools import combinations, product
import unittest


def triples(text):
    return {tuple(map(int, t)) for t in text.split()}


PLANE = triples('014 015 023 025 034 123 124 135 245 345')
TRUNK = (0, 1, 4)
FIXED = triples('012 018 023 034 045 056 067 078 134 146 157 158 248 268 368 467')
X = (triples('235 247 378 458'), triples('237 245 358 478'))
Y = (triples('127 136 256 357'), triples('126 137 257 356'))


def pages(p):
    private = [(2, 3, 5)] + [tuple(range(i, i+3)) for i in range(6, 3*p+3, 3)]
    facets = set()
    for u, v, w in private:
        image = (0, 1, u, v, 4, w)
        facets.update(tuple(sorted(image[x] for x in t)) for t in PLANE)
    rows = []
    for i in range(3):
        anchor = [0]*(3*p+3)
        center = anchor.copy()
        for j, a in enumerate(TRUNK):
            anchor[a] = 1 + int(j == i)
            center[a] = int(j == (i+1) % 3)
        for h, group in enumerate(private):
            d = 2*h + 2
            anchor[group[i]] = 2
            center[group[i]] = 4*p-d
            center[group[(i+1) % 3]] = d-1
            center[group[(i+2) % 3]] = d
        rows.extend(((anchor, 4), (center, 4*p)))
    return facets, rows


def completions(lengths):
    """Fix the link of 0. Branch on all ways to finish one outstanding pair."""
    n = 1 + sum(lengths)
    link = []
    a = 1
    for length in lengths:
        for i in range(length):
            b = a + (i+1) % length
            link.append((0, min(a+i, b), max(a+i, b)))
        a += length
    need = {e: 2 for e in combinations(range(1, n), 2)}
    for _, b, c in link:
        need[b, c] -= 1
    pool = {e: set() for e in need}
    candidates = list(combinations(range(1, n), 3))
    pairs = [list(combinations(t, 2)) for t in candidates]
    for j, group in enumerate(pairs):
        for e in group:
            pool[e].add(j)
    chosen = []

    def visit():
        if len(chosen) == (n-1)*(n-3)//3:
            assert not any(need.values())
            yield link + [candidates[t] for t in chosen]
            return
        best = None
        for e, k in need.items():
            if k:
                surplus = len(pool[e]) - k
                if surplus < 0:
                    return
                if best is None or surplus < best:
                    best, key = surplus, e
                    if not best:
                        break
        for block in combinations(sorted(pool[key]), need[key]):
            removed = set(block)
            for t in block:
                for e in pairs[t]:
                    need[e] -= 1
                    if not need[e]:
                        removed.update(pool[e])
            for t in removed:
                for e in pairs[t]:
                    pool[e].remove(t)
            chosen.extend(block)
            yield from visit()
            for t in removed:
                for e in pairs[t]:
                    pool[e].add(t)
            for t in block:
                chosen.pop()
                for e in pairs[t]:
                    need[e] += 1

    yield from visit()


def surface_type(faces):
    """Return N or O with split count, or '-' for disconnected triangle graph."""
    owners = defaultdict(list)
    links = [defaultdict(set) for _ in range(9)]
    for j, (a, b, c) in enumerate(faces):
        for edge, sign in [((a, b), 1), ((b, c), 1), ((a, c), -1)]:
            owners[edge].append((j, sign))
        for i, x, y in ((a, b, c), (b, a, c), (c, a, b)):
            links[i][x].add(y)
            links[i][y].add(x)
    adj = defaultdict(list)
    for (i, a), (j, b) in owners.values():
        adj[i].append((j, -a*b))
        adj[j].append((i, -a*b))
    stack = [0]
    signs = {0: 1}
    orientable = True
    while stack:
        j = stack.pop()
        for i, sign in adj[j]:
            if i not in signs:
                signs[i] = signs[j]*sign
                stack.append(i)
            elif signs[i] != signs[j]*sign:
                orientable = False
    if len(signs) < len(faces):
        return '-'
    splits = 0
    for link in links:
        unseen = set(link)
        stack = [unseen.pop()]
        while stack:
            for x in link[stack.pop()]:
                if x in unseen:
                    unseen.remove(x)
                    stack.append(x)
        splits += bool(unseen)
    return ('O' if orientable else 'N') + str(splits)


def cup_rank(faces):
    # Eliminate vertex coboundaries by requiring all edges out of 0 to be zero.
    edges = {e: i for i, e in enumerate(combinations(range(1, 9), 2))}

    def pivots(rows):
        heads = {}
        for row in rows:
            while row:
                i = row.bit_length() - 1
                if i not in heads:
                    heads[i] = row
                    break
                row ^= heads[i]
        return heads

    equations = pivots(sum(1 << edges[e] for e in combinations(t, 2) if e in edges)
                       for t in faces)
    basis = []
    for i in range(len(edges)):
        if i not in equations:
            x = 1 << i
            for j in sorted(equations):
                if (x & equations[j]).bit_count() % 2:
                    x |= 1 << j
            basis.append({e for e in edges if x >> edges[e] & 1})
    assert len(basis) == 5
    return len(pivots(sum((sum((a, b) in r and (b, c) in s for a, b, c in faces) % 2) << i
                          for i, s in enumerate(basis)) for r in basis))


class PlaneMinimum(unittest.TestCase):
    def test_pages(self):
        marks = {(1, 2), (1, 3), (2, 4), (3, 5), (4, 5)}
        self.assertTrue(all(len(marks.intersection(combinations(t, 2))) % 2 == 0 for t in PLANE))
        self.assertEqual(len(marks.intersection(combinations((0, 1, 2), 2))), 1)
        for p in (2, 3, 7):
            facets, rows = pages(p)
            self.assertEqual(len(facets), 9*p+1)
            legal = {s for t in facets for size in range(4) for s in combinations(t, size)}
            for size in range(3*p+4 if p == 2 else 5):
                for f in combinations(range(3*p+3), size):
                    self.assertEqual(all(sum(w[i] for i in f) <= b for w, b in rows), f in legal)
        small = [('432210400', 8), ('140232040', 8), ('312042004', 8),
                 ('004413621', 8), ('102303051', 6), ('013203105', 6)]
        for mask in range(512):
            f = {i for i in range(9) if mask >> i & 1}
            self.assertEqual(all(sum(int(w[i]) for i in f) <= b for w, b in small),
                             any(f.issubset(t) for t in pages(2)[0]))

    def test_lower(self):
        # Compare multisets by counts, independently of the weighted solver.
        faces, _ = pages(2)
        legal = {s for t in faces for size in range(4) for s in combinations(t, size)}
        sums = {tuple(sorted(a+b)) for a, b in product(legal, repeat=2)}
        pairs = list(combinations((2, 3, 5, 6, 7, 8), 2))
        cross = [e for e in pairs if e not in legal]
        left = set(combinations(range(6), 3)) - PLANE
        right = set(combinations((0, 1, 4, 6, 7, 8), 3)) - legal
        demands = left | right | set(cross)

        def trade(a, b):
            return tuple(sorted(a+b)) in sums

        self.assertEqual((len(demands), sum(trade(a, b) for a, b in combinations(demands, 2))),
                         (29, 174))
        for side in (left, right):
            self.assertEqual(len(side), 10)
            for x, y in combinations(side, 2):
                self.assertEqual(not trade(x, y), len(set(x) & set(y)) == 2)
            for group in combinations(side, 3):
                self.assertTrue(any(trade(x, y) for x, y in combinations(group, 2)))
            leaves = [t for t in side if len(set(t) & set(TRUNK)) == 1]
            self.assertEqual(len(leaves), 3)
            self.assertTrue(all(trade(a, b) for a, b in combinations(leaves, 2)))
            for t in side:
                if len(set(t) & set(TRUNK)) == 2:
                    for e in cross:
                        if not set(e) & set(t):
                            self.assertTrue(trade(t, e))
        for a, b in combinations(cross, 2):
            if set(a).isdisjoint(b):
                self.assertTrue(trade(a, b))

    def test_switches(self):
        data = {(0, 0): ('N1', 4), (0, 1): ('N0', 5),
                (1, 0): ('N4', 1), (1, 1): ('N2', 3)}
        for (a, b), expected in data.items():
            faces = FIXED | X[a] | Y[b]
            self.assertEqual(len(faces), 24)
            self.assertEqual(Counter(e for t in faces for e in combinations(t, 2)),
                             Counter({e: 2 for e in combinations(range(9), 2)}))
            self.assertEqual((surface_type(faces), cup_rank(faces)), expected)
        start = FIXED | X[0] | Y[0]
        for drop, add, expected in [('134 158 235 248', '135 148 234 258', ('O3', 2)),
                                    ('134 157 378 458', '137 145 348 578', ('O1', 4))]:
            faces = (start - triples(drop)) | triples(add)
            self.assertEqual(len(faces), 24)
            self.assertEqual(Counter(e for t in faces for e in combinations(t, 2)),
                             Counter({e: 2 for e in combinations(range(9), 2)}))
            self.assertEqual((surface_type(faces), cup_rank(faces)), expected)

    def test_link_census(self):
        for L, count in [((3,), 1), ((5,), 1), ((6,), 2), ((3, 3), 0)]:
            self.assertEqual(len(list(completions(L))), count)
        a, b = completions((6,))
        self.assertEqual({tuple(sorted(7-i if i else 0 for i in t)) for t in a}, set(b))
        self.assertEqual(Counter(e for t in PLANE for e in combinations(t, 2)),
                         Counter({e: 2 for e in combinations(range(6), 2)}))
        self.assertIn((0, 1, 4), PLANE)
        self.assertNotIn((0, 1, 2), PLANE)
        order = ('N0', 'N1', 'N2', 'N4', 'O1', 'O3', '-')
        for L, counts in [((8,), (32, 128, 224, 80, 16, 80, 8)),
                          ((3, 5), (0, 60, 180, 120, 0, 90, 33)),
                          ((4, 4), (0, 0, 128, 256, 16, 128, 24))]:
            ctr = Counter(map(surface_type, completions(L)))
            self.assertEqual(ctr, Counter(dict(zip(order, counts))))


if __name__ == '__main__':
    unittest.main()
