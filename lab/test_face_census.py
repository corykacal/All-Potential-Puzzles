"""Independent nonempty-face census. See research/spaces/face_census.md.

Run directly for fast tests. Add --full for all complexes through six vertices.
Only the Python standard library is required. A face is a bit mask of vertices.
"""

from itertools import permutations
from math import comb, factorial
import sys
import unittest


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def submasks(x):
    """Nonempty submasks, with supersets before their proper subsets."""
    y = x
    while y:
        yield y
        y = (y - 1) & x


def complexes(n):
    """One representative per relabeling class, with labeled multiplicity."""
    vertices = tuple(1 << i for i in range(n))
    masks = range(1 << n)
    group = [tuple(sum(p[i] for i in range(n) if f & vertices[i]) for f in masks)
             for p in permutations(vertices)]
    levels = [[f for f in masks if f.bit_count() == k] for k in range(n + 1)]

    def extend(faces, k, stabilizer):
        eligible = [] if k > n else [
            f for f in levels[k] if all(f ^ v in faces for v in bits(f))]
        if not eligible:
            yield faces, factorial(n) // len(stabilizer)
            return
        # The previous levels are fixed. Mark each orbit of new subsets once.
        flags = {f: 1 << i for i, f in enumerate(eligible)}
        action = [(p, [flags[p[f]] for f in eligible]) for p in stabilizer]
        seen = bytearray(1 << len(eligible))
        for mask in range(len(seen)):
            if seen[mask]:
                continue
            selected = [v.bit_length() - 1 for v in bits(mask)]
            fixed = []
            for p, images in action:
                target = sum(images[i] for i in selected)
                seen[target] = 1
                if target == mask:
                    fixed.append(p)
            yield from extend(faces.union(eligible[i] for i in selected), k + 1, fixed)

    yield from extend(frozenset(vertices), 2, group)


def bfs(graph, start):
    """Plain unweighted search. Count all shortest vertex sequences."""
    queue = [start]
    distance, ways = {start: 0}, {start: 1}
    for x in queue:
        d = distance[x] + 1
        for y in graph[x]:
            if y not in distance:
                queue.append(y)
                distance[y], ways[y] = d, 0
            if distance[y] == d:
                ways[y] += ways[x]
    return {x: (distance[x], ways[x]) for x in queue}


def direct_count(faces, a, b):
    """Count flip orders by subtracting those with a last forbidden prefix."""
    d = a ^ b
    m = d.bit_count()
    count = factorial(m)
    later = []
    for f in submasks(d):
        if a ^ f in faces:
            continue
        # After reaching f, exclude suffixes by their last later violation.
        clean = factorial(m - f.bit_count())
        for g, ways in later:
            if f & g == f:
                clean -= factorial((g ^ f).bit_count()) * ways
        count -= factorial(f.bit_count()) * clean
        if clean:
            later.append((f, clean))
    return count


def predictions(faces):
    """Predict distance, count and count on the sparsest permitted complex."""
    vertices = tuple(x for x in faces if x.bit_count() == 1)
    graph = {x: [y for y in vertices if x != y and x | y in faces] for x in vertices}
    paths = {x: bfs(graph, x) for x in graph}
    members = {a: tuple(bits(a)) for a in faces}
    ends = {}

    def attachments(a):
        if a not in ends:
            size = len(members[a])
            out = {}
            for x in vertices:
                if x & a:
                    continue
                value = sum(factorial(s.bit_count()) * factorial(size - s.bit_count())
                            for s in submasks(a) if s | x in faces)
                if value:
                    out[x] = value
            ends[a] = out
        return ends[a]

    def predict(a, b):
        if a & b:
            base = factorial((a & ~b).bit_count()) * factorial((b & ~a).bit_count())
            return (a ^ b).bit_count(), direct_count(faces, a, b), base
        nearest, ways = len(vertices) + 1, 0
        for x in members[a]:
            for y in members[b]:
                d, count = paths[x].get(y, (len(vertices) + 1, 0))
                if d < nearest:
                    nearest, ways = d, count
                elif d == nearest:
                    ways += count
        if not ways:
            return None, 0, 0
        p, q = len(members[a]), len(members[b])
        base = ways * factorial(p - 1) * factorial(q - 1)
        if nearest == 1:
            total = direct_count(faces, a, b)
        else:
            total = 0
            for x, u in attachments(a).items():
                for y, v in attachments(b).items():
                    d, count = paths[x].get(y, (None, 0))
                    if d == nearest - 2:
                        total += u * count * v
        return p + q + 2 * nearest - 2, total, base

    return predict


def census(n):
    classes = labeled = comparisons = pairs = disconnected = 0
    bound = max(1, comb(n, n // 2) - 1)
    attained = False
    for faces, weight in complexes(n):
        classes += 1
        labeled += weight
        graph = {f: [] for f in faces}
        for f in faces:
            for v in bits(f):
                if f != v:
                    graph[f].append(f ^ v)
                    graph[f ^ v].append(f)
        predict = predictions(faces)
        ordered = sorted(faces)
        for i, a in enumerate(ordered):
            observed = bfs(graph, a)
            for b in ordered[i:]:
                comparisons += 1
                pairs += weight
                distance, count, base = predict(a, b)
                if (distance, count) != observed.get(b, (None, 0)):
                    raise AssertionError((faces, a, b, distance, count, observed.get(b)))
                if not base:
                    disconnected += weight
                elif not base <= count <= base * bound:
                    raise AssertionError((faces, a, b, base, count, bound))
                elif count == base * bound:
                    attained = True
    if not attained:
        raise AssertionError(("unattained", n, bound))
    return classes, labeled, comparisons, pairs, disconnected


class FaceCensusTests(unittest.TestCase):
    def test_orbit_coverage(self):
        # Exhaust the 2^11 choices above the four compulsory singleton faces.
        vertices = {1, 2, 4, 8}
        optional = sorted(set(range(1, 16)) - vertices)
        raw = set()
        for mask in range(1 << len(optional)):
            family = frozenset(vertices.union(f for i, f in enumerate(optional) if mask >> i & 1))
            if all(f == x or f ^ x in family for f in family for x in bits(f)):
                raw.add(family)
        for family, weight in complexes(4):
            orbit = {frozenset(sum(p[i] for i in range(4) if f >> i & 1) for f in family)
                     for p in permutations(vertices)}
            self.assertEqual(len(orbit), weight)
            self.assertTrue(orbit <= raw)
            raw.difference_update(orbit)
        self.assertFalse(raw)

    def test_singleton_lifts(self):
        # Two filled triangles sharing an edge. A shortest path cannot use
        # either triangular state, even though both are valid intermediate poses.
        faces = set(submasks(7)) | set(submasks(14))
        graph = {a: [b for b in faces if (a ^ b).bit_count() == 1] for a in faces}
        level = [(1,)]
        for _ in range(4):
            self.assertTrue(all(path[-1] != 8 for path in level))
            level = [path + (v,) for path in level for v in graph[path[-1]] if v not in path]
        self.assertEqual({path for path in level if path[-1] == 8},
                         {(1, 3, 2, 10, 8), (1, 5, 4, 12, 8)})

    def test_shared_vertex_and_missing_triangle(self):
        # Edges 01 and 12 can lose 0 then gain 2. Opposite order needs 012.
        graph = frozenset(range(1, 7))
        self.assertEqual(predictions(graph)(3, 6), (2, 1, 1))
        self.assertEqual(predictions(graph | {7})(3, 6), (2, 2, 1))

    def test_distant_cliques(self):
        a, b, middle = 3, 12, 16
        rich = set(submasks(a | middle)) | set(submasks(b | middle))
        sparse = rich - {a | middle, b | middle}
        self.assertEqual(predictions(sparse)(a, b), (6, 4, 4))
        self.assertEqual(predictions(rich)(a, b), (6, 16, 4))

    def test_complete_graph(self):
        dense = set(range(1, 64))
        sparse = {f for f in dense if f.bit_count() <= 2} | {7, 56}
        self.assertEqual(predictions(sparse)(7, 56), (6, 36, 36))
        self.assertEqual(predictions(dense)(7, 56), (6, 684, 36))

    def test_census(self):
        # classes, labeled complexes, pairs tested, weighted pairs, unreachable
        expected = {
            1: (1, 1, 1, 1, 0),
            2: (2, 2, 9, 9, 1),
            3: (5, 9, 80, 130, 12),
            4: (20, 114, 985, 4901, 187),
            5: (180, 6894, 27791, 964386, 5740),
            6: (16143, 7785062, 8538074, 4050867190, 697651),
        }
        for n in range(1, 7 if FULL else 5):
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
