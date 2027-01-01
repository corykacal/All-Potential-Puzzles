"""Compare adjacent swaps of shortest visible toggle words with a triangle test.

Run with Python 3.10+ and --full to include every labeled five-vertex complex.
No implementation or path oracle from the face compiler is used.
"""

from itertools import combinations
import sys
import unittest


def complexes(n):
    """All labeled complexes with n singleton faces and no empty playing state."""
    units = tuple(1 << i for i in range(n))
    optional = [s for s in range(1, 1 << n) if s not in units]
    faces = set(units)

    def visit(i):
        if i == len(optional):
            yield frozenset(faces)
            return
        yield from visit(i + 1)
        f = optional[i]
        # Numeric order visits every proper subface before its supersets.
        if all(f ^ u in faces for u in units if f & u):
            faces.add(f)
            yield from visit(i + 1)
            faces.remove(f)

    yield from visit(0)


def shortest(graph, starts):
    """List every shortest state sequence, including all ties between sources."""
    todo = list(starts)
    paths = {s: [(s,)] for s in todo}
    for u in todo:
        for v in graph[u]:
            if v not in paths:
                todo.append(v)
                paths[v] = []
            if not paths[v] or len(paths[v][0]) == len(paths[u][0]) + 1:
                paths[v].extend(p + (v,) for p in paths[u])
    return paths


def components(items, adjacent):
    pending = set(items)
    while pending:
        group = [pending.pop()]
        for x in group:
            for y in adjacent(x):
                if y in pending:
                    pending.remove(y)
                    group.append(y)
        yield frozenset(group)


def swaps(word):
    # Membership in the complete shortest-word set checks legality of the swap.
    for j in range(1, len(word)):
        yield word[:j-1] + (word[j], word[j-1]) + word[j+1:]


def crossing(word, a, b):
    """Extract last departure, interior vertices in arrival order, first arrival."""
    left = next(v for v in reversed(word) if v & a)
    right = next(v for v in word if v & b)
    middle = dict.fromkeys(v for v in word if not v & (a | b))
    return (left, *middle, right)


def predicted(faces, a, b, words, routes):
    if a & b:
        return {frozenset(words)}
    # Independently enumerate all shortest graph paths joining the two sets.
    paths = [p for v in routes if v & b for p in routes[v]]
    length = min(map(len, paths), default=0)
    seams = {p: set() for p in paths if len(p) == length}
    for w in words:
        seams[crossing(w, a, b)].add(w)
    if not all(seams.values()):
        raise AssertionError(("missing graph path", faces, a, b, seams))

    def neighbors(p):
        for q in seams:
            # Length two gives the mixed-triangle test. At longer lengths
            # these changes keep the interior fixed and vary one endpoint.
            if p[1:] == q[1:] and p[0] | q[0] | p[1] in faces:
                yield q
            if p[:-1] == q[:-1] and p[-1] | q[-1] | p[-2] in faces:
                yield q

    return {frozenset().union(*(seams[p] for p in group))
            for group in components(seams, neighbors)}


def audited_pairs(faces, start=None, goal=None):
    vertices = [v for v in faces if v.bit_count() == 1]
    graph = {u: [v for v in vertices if u != v and u | v in faces] for u in vertices}
    moves = {s: [s ^ u for u in vertices if s ^ u in faces] for s in faces}
    starts = [start] if start is not None else sorted(faces)
    for i, a in enumerate(starts):
        visible = shortest(moves, [a])
        routes = shortest(graph, (v for v in vertices if v & a))
        for b in [goal] if goal is not None else starts[i:]:
            words = {tuple(x ^ y for x, y in zip(p, p[1:])) for p in visible.get(b, ())}
            actual = set(components(words, swaps))
            expected = predicted(faces, a, b, words, routes)
            if actual != expected:
                raise AssertionError((faces, a, b, actual, expected))
            yield actual


def sizes(faces):
    groups, = audited_pairs(faces, 7, 56)
    return sorted(map(len, groups))


def census(n):
    cases = pairs = unreachable = paths = groups = 0
    for faces in complexes(n):
        cases += 1
        for components_found in audited_pairs(faces):
            pairs += 1
            unreachable += not components_found
            paths += sum(map(len, components_found))
            groups += len(components_found)
    return cases, pairs, unreachable, paths, groups


OPEN = frozenset(range(1, 64))
BRIDGE = frozenset(f for f in OPEN if f <= 7 or not f & 7 or f.bit_count() == 2)


class SwapTests(unittest.TestCase):
    def test_exchange(self):
        self.assertEqual(sizes(BRIDGE), [4] * 9)
        self.assertEqual(sizes(OPEN - {63}), [648])
        self.assertEqual(sizes(OPEN), [684])

    def test_equal_counts_distinct_components(self):
        # Add triples 124,134,234 versus 124,125,126. Both give 48 words.
        self.assertEqual(sizes(BRIDGE | {11, 13, 14}), [4] * 6 + [24])
        self.assertEqual(sizes(BRIDGE | {11, 19, 35}), [4] * 3 + [12] * 3)

    def test_all_spanning_tree_subsets(self):
        # One tree of eight links on the nine crossing pairs. No mixed
        # four-face is allowed, so each path passes through its exact pair.
        old, new = (1, 2, 4), (8, 16, 32)
        tree = [b | edge for b in new for edge in (3, 6)] + [25, 49]
        for k in range(9):
            for triples in combinations(tree, k):
                actual = sizes(BRIDGE.union(triples))
                self.assertEqual(len(actual), 9 - k)
                count = 0
                for a in old:
                    for b in new:
                        r = sum(a | b | x in triples for x in old)
                        s = sum(a | b | y in triples for y in new)
                        count += (2 + r) * (2 + s)
                self.assertEqual(sum(actual), count)

    def test_two_interior_routes(self):
        # A=123, B=456. Through 7-8 the end choices split 2 by 2.
        # Through 7-9 they split 2 by 3. All pair contacts are present
        # at each join, but only the displayed triples are filled.
        facets = [(1,2,3), (4,5,6), (1,2,7), (3,7), (7,8), (7,9),
                  (4,5,8), (6,8), (4,9), (5,9), (6,9)]
        board = {sum(1 << (i-1) for i in s) for face in facets
                 for k in range(1, len(face)+1) for s in combinations(face, k)}
        found = sizes(board)
        self.assertEqual((sum(found), len(found)), (112, 10))

    def test_labeled(self):
        # complexes, pairs (including equal), unreachable, words, components
        expected = {
            1: (1, 1, 0, 1, 1),
            2: (2, 9, 1, 8, 8),
            3: (9, 130, 12, 136, 121),
            4: (114, 4901, 187, 7647, 5121),
            5: (6894, 964386, 5740, 2808171, 1109516),
        }
        for n in range(1, 6 if FULL else 5):
            result = census(n)
            self.assertEqual(result, expected[n], n)
            if FULL:
                print(n, *result, flush=True)


FULL = False
if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()
