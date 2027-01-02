"""Eight ten-label gate settings. See research/spaces/ten_trades.md.

Run without arguments to verify. Give e.g. 110 to print optimal counter sets.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import factorial
import sys
import unittest


def triples(text):
    return {tuple(map(int, word)) for word in text.split()}


CORE = triples("019 056 067 123 134 147 159 167 168 248 257 268 279 369 378 379 469 489")
TRADE = [(triples(a), triples(b)) for a, b in (
    ("012 089 158 259", "018 029 125 589"),
    ("038 047 345 578", "034 078 358 457"),
    ("023 045 246 356", "024 035 236 456")
)]
SETTINGS = tuple(product((0, 1), repeat=3))


def board(x, y, z):
    return CORE | TRADE[0][x] | TRADE[1][y] | TRADE[2][z]


def pairs(faces):
    return Counter(e for face in faces for e in combinations(face, 2))


def surface(faces):
    """Check triangle adjacency, orientation propagation, and link cycles."""
    owners = defaultdict(list)
    links = [defaultdict(set) for _ in range(10)]
    for a, b, c in faces:
        for i, j, k, sign in ((a, b, c, 1), (b, a, c, -1), (c, a, b, 1)):
            owners[j, k].append(((a, b, c), sign))
            links[i][j].add(k)
            links[i][k].add(j)
    graph = defaultdict(list)
    for (i, a), (j, b) in owners.values():
        graph[i].append((j, -a*b))
        graph[j].append((i, -a*b))
    stack = [min(faces)]
    sign = {stack[0]: 1}
    orientable = True
    while stack:
        i = stack.pop()
        for j, multiplier in graph[i]:
            required = sign[i]*multiplier
            if j not in sign:
                sign[j] = required
                stack.append(j)
            elif sign[j] != required:
                orientable = False
    profile = []
    for link in links:
        unseen = set(link)
        sizes = []
        while unseen:
            stack = [unseen.pop()]
            size = 0
            while stack:
                v = stack.pop()
                size += 1
                for w in link[v]:
                    if w in unseen:
                        unseen.remove(w)
                        stack.append(w)
            sizes.append(size)
        profile.append(tuple(sorted(sizes)))
    return len(sign), orientable, profile


def hit(faces, red, blue):
    return sum((a, b) in red and (b, c) in blue for a, b, c in faces) % 2


def optimal(faces):
    """Solve the binary marking equations and return dual lists of actual counters."""
    # Remove vertex coboundaries by setting all nine edges at vertex 0 to zero.
    edges = {e: i for i, e in enumerate(combinations(range(1, 10), 2))}
    equations = {}
    for t in sorted(faces):
        row = sum(1 << edges[e] for e in combinations(t, 2) if e in edges)
        while row:
            j = row.bit_length() - 1
            if j not in equations:
                equations[j] = row
                break
            row ^= equations[j]
    basis = []
    for i in range(len(edges)):
        if i not in equations:
            x = 1 << i
            for j in sorted(equations):
                if (x & equations[j]).bit_count() % 2:
                    x |= 1 << j
            basis.append({e for e in edges if x >> edges[e] & 1})
    # Pair every basis marking with every other, then reduce rows and track reds.
    reds = basis.copy()
    matrix = [sum(hit(faces, r, b) << j for j, b in enumerate(basis)) for r in reds]
    blues = []
    for j, blue in enumerate(basis):
        k = len(blues)
        pivot = next((i for i in range(k, len(matrix)) if matrix[i] >> j & 1), None)
        if pivot is None:
            continue
        blues.append(blue)
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        reds[k], reds[pivot] = reds[pivot], reds[k]
        for i in range(len(matrix)):
            if i != k and matrix[i] >> j & 1:
                matrix[i] ^= matrix[k]
                reds[i] = reds[i] ^ reds[k]
    return len(basis), reds[:len(blues)], blues


def forced_trade(a, t):
    """Canonical form if one trade goes from a surface to six split vertices."""
    b = a + 1
    drop = {(0, 1, 2), (0, a, b), tuple(sorted((1, b, t))), tuple(sorted((2, a, t)))}
    add = {(0, 1, b), (0, 2, a), tuple(sorted((1, 2, t))), tuple(sorted((a, b, t)))}
    return drop, add


def completions(drop, add):
    """Close an unfinished pair at each branch. Exclude every replacement triple."""
    start = triples("012 023 034 045 056 067 078 089 019") | drop
    used = pairs(start)
    need = {e: 2 - used[e] for e in combinations(range(1, 10), 2)}
    pool = {e: set() for e in need}
    edges = {}
    for t in combinations(range(1, 10), 3):
        if t in start or t in add:
            continue
        group = list(combinations(t, 2))
        if all(need[e] for e in group):
            edges[t] = group
            for e in group:
                pool[e].add(t)
    chosen = []

    def visit():
        best = 100
        key = None
        for e, k in need.items():
            if k:
                surplus = len(pool[e]) - k
                if surplus < 0:
                    return
                if surplus < best:
                    best, key = surplus, e
                    if not best:
                        break
        if key is None:
            yield start.union(chosen)
            return
        for block in combinations(sorted(pool[key]), need[key]):
            # Two distinct triples covering key share no other pair.
            removed = set(block)
            for t in block:
                for e in edges[t]:
                    need[e] -= 1
                    if not need[e]:
                        removed.update(pool[e])
            for t in removed:
                for e in edges[t]:
                    pool[e].remove(t)
            chosen.extend(block)
            yield from visit()
            for t in removed:
                for e in edges[t]:
                    pool[e].add(t)
            for t in block:
                chosen.pop()
                for e in edges[t]:
                    need[e] += 1

    yield from visit()


class TenTrades(unittest.TestCase):
    def test_timing(self):
        self.assertEqual(len(CORE), 18)
        for a, b in TRADE:
            self.assertEqual((len(a), len(b)), (4, 4))
            self.assertEqual(pairs(a), pairs(b))
        self.assertEqual(len(CORE.union(*(a | b for a, b in TRADE))), 42)
        for setting in SETTINGS:
            faces = board(*setting)
            self.assertEqual(len(faces), 30)
            self.assertEqual(pairs(faces), Counter({e: 2 for e in combinations(range(10), 2)}))
            self.assertEqual(Counter(v for t in faces for v in t), Counter({v: 9 for v in range(10)}))
            counts = (10, 45, len(faces))
            self.assertEqual(2**10 + sum(counts), 1109)
            self.assertEqual(sum(c*factorial(s)*factorial(10-s)
                                 for s, c in enumerate(counts, 1)), 8164800)

    def test_ranks_and_markings(self):
        for x, y, z in SETTINGS:
            faces = board(x, y, z)
            count, orientable, links = surface(faces)
            self.assertEqual((count, orientable), (30, False))
            splits = [(1-y)*(1-z), 0, 2-x-z, y*(1-z), 1-z, 1-y, 0, 1-y, 0, 0]
            self.assertEqual([len(parts)-1 for parts in links], splits)
            r = 1 + x + 2*y + 3*z
            self.assertEqual(7 - sum(splits), r)
            dim, red, blue = optimal(faces)
            self.assertEqual((dim, len(red), len(blue)), (7, r, r))
            for marks in red + blue:
                for t in faces:
                    self.assertEqual(len(marks.intersection(combinations(t, 2))) % 2, 0)
            for i, a in enumerate(red):
                for j, b in enumerate(blue):
                    self.assertEqual(hit(faces, a, b), int(i == j))

    def test_rank_four(self):
        for setting, vertices, triangle in [((0, 0, 1), (2, 5, 7), True),
                                            ((1, 1, 0), (2, 3, 4), False)]:
            faces = board(*setting)
            links = surface(faces)[2]
            self.assertEqual(sorted(links), [(3, 6), (4, 5), (4, 5)] + [(9,)]*7)
            self.assertEqual(tuple(i for i, parts in enumerate(links) if len(parts) > 1), vertices)
            self.assertEqual(vertices in faces, triangle)

    def test_jump_five(self):
        base = triples("012 019 023 034 045 056 067 078 089 123 134 148 157 159 167 "
                       "168 246 247 258 259 268 279 356 357 369 378 389 458 469 479")
        other = (base - triples("123 148 247 378")) | triples("124 138 237 478")
        for faces, r in [(base, 2), (other, 7)]:
            self.assertEqual(pairs(faces), Counter({e: 2 for e in combinations(range(10), 2)}))
            size, orientable, links = surface(faces)
            self.assertEqual((size, orientable), (30, False))
            self.assertEqual(sum(len(p)-1 for p in links), 7-r)
            self.assertEqual(len(optimal(faces)[1]), r)

    def test_no_jump_six(self):
        table = {(4, 3): (1094, 0), (4, 6): (3686, 95), (4, 7): (8070, 220),
                 (5, 3): (3299, 129), (5, 7): (3910, 94), (5, 8): (8034, 158)}
        for (a, t), expected in table.items():
            drop, add = forced_trade(a, t)
            self.assertEqual(pairs(drop), pairs(add))
            total = full = 0
            for faces in completions(drop, add):
                total += 1
                if surface(faces)[2] != [(9,)]*10:
                    continue
                full += 1
                after = (faces - drop) | add
                size, orientable, links = surface(after)
                self.assertNotEqual((size, orientable, sum(len(p)-1 for p in links)),
                                    (30, False, 6))
            self.assertEqual((total, full), expected)


if __name__ == "__main__":
    if len(sys.argv) == 2 and len(sys.argv[1]) == 3 and set(sys.argv[1]) <= {"0", "1"}:
        _, red, blue = optimal(board(*map(int, sys.argv[1])))
        for i, marks in enumerate(zip(red, blue), 1):
            for color, row in zip(("red ", "blue"), marks):
                print(i, color, *[f"{a}{b}" for a, b in sorted(row)])
    else:
        unittest.main()
