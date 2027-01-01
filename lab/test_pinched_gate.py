"""Finite checks for the eight-number gate, using only the standard library."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import factorial
import unittest


COMMON = "135 136 147 148 157 168 237 238 245 246 458 467"
TORUS = frozenset((COMMON+" 257 268 358 367").split())
PINCH = frozenset((COMMON+" 258 267 357 368").split())
LABELS = "12345678"
MISSING = {"12", "34", "56", "78"}


def groups(labels, k):
    return {"".join(t) for t in combinations(labels, k)}


EDGES = groups(LABELS, 2) - MISSING
CELLS = {t for t in groups(LABELS, 3) if groups(t, 2) <= EDGES}


def components(graph):
    unseen = set(graph)
    while unseen:
        batch = [unseen.pop()]
        for v in batch:
            for w in graph[v]:
                if w in unseen:
                    unseen.remove(w)
                    batch.append(w)
        yield frozenset(batch)


def decompose(faces):
    """Compute links and dual adjacency directly. No matching model used."""
    links = defaultdict(lambda: defaultdict(set))
    incidence = defaultdict(list)
    for t in faces:
        for a, b, c in (t, t[1:]+t[:1], t[2:]+t[:2]):
            links[a][b].add(c)
            links[a][c].add(b)
            incidence["".join(sorted((a, b)))].append((t, 1 if a < b else -1))
    split = {i: tuple(components(graph)) for i, graph in links.items()}
    dual = {t: {} for t in faces}
    for (a, u), (b, v) in incidence.values():
        dual[a][b] = dual[b][a] = -u*v
    return split, dual


def consistent(dual, *, coloring=False):
    sign = {}
    for root in dual:
        if root in sign:
            continue
        sign[root] = 1
        todo = [root]
        for v in todo:
            for w, relation in dual[v].items():
                expected = sign[v]*(-1 if coloring else relation)
                if w in sign and sign[w] != expected:
                    return False
                if w not in sign:
                    sign[w] = expected
                    todo.append(w)
    return True


def classify(faces):
    links, dual = decompose(faces)
    parts = list(components(dual))
    sizes = []
    for part in parts:
        # A link component is a vertex of the normalized surface.
        n = sum(any(i in t and set(t)-{i} <= segment for t in part)
                for i, link in links.items() for segment in link)
        sizes.append((n, len(part)))
    return tuple(sorted(sizes)), consistent(dual)


def designs(edges):
    """Complete a most constrained pair, choosing its remaining triangles at once."""
    cells = {t: groups(t, 2) for t in groups("".join(sorted(set("".join(edges)))), 3)
             if groups(t, 2) <= edges}
    incident = {e: {t for t in cells if e in cells[t]} for e in edges}
    left = dict.fromkeys(edges, 2)
    chosen = set()

    def extend():
        key, best = None, None
        for e, need in left.items():
            if not need:
                continue
            options = [t for t in incident[e]-chosen if all(left[f] for f in cells[t])]
            if len(options) < need:
                return
            if key is None or len(options) < len(best):
                key, best = e, options
        if key is None:
            yield frozenset(chosen)
            return
        # Two different triangles containing key share no second edge.
        for pack in combinations(best, left[key]):
            chosen.update(pack)
            for t in pack:
                for e in cells[t]:
                    left[e] -= 1
            yield from extend()
            for t in pack:
                for e in cells[t]:
                    left[e] += 1
            chosen.difference_update(pack)

    yield from extend()


def slots(faces):
    """Label-pair slots and gate slot, keeping the order of both labels."""
    hist = Counter()
    for before in groups(LABELS, 1) | EDGES | faces:
        gate = len(before)+1
        for a, b in combinations(LABELS, 2):
            left = int(a in before)+int(b in before)
            ways = factorial(len(before)-left)*factorial(6-len(before)+left)
            for i in range(1, 10):
                if i == gate or (i < gate) != (a in before):
                    continue
                for j in range(1, 10):
                    if j != i and j != gate and (j < gate) == (b in before):
                        hist[a+b, i, j, gate] += ways
    return hist


def normalized_marks(faces):
    """Solve the zero-parity equations after clearing a spanning tree."""
    tree = "13 14 15 16 17 18 23".split()
    for a, b in product((0, 1), repeat=2):
        marking = dict.fromkeys(tree, 0)
        marking.update({"25": a, "26": b})
        while len(marking) < len(EDGES):
            for t in faces:
                edges = groups(t, 2)
                missing = edges-marking.keys()
                if len(missing) == 1:
                    marking[missing.pop()] = sum(marking.get(e, 0) for e in edges) % 2
                    break
            else:
                raise AssertionError("Two free edges did not determine the marking.")
        marks = {e for e in marking if marking[e]}
        if any(len(groups(t, 2) & marks) % 2 for t in faces):
            raise AssertionError("Inconsistent marking.")
        yield marks


def moves(boards):
    graph = {v: set() for v in boards}
    for a, b in combinations(boards, 2):
        if len(a-b) == 4:
            # Check that the changed blocks are two sides of a Pasch trade.
            used = set("".join(a-b))
            covered = {e for t in a-b for e in groups(t, 2)}
            if (len(used) != 6 or len(covered) != 12 or
                    covered != {e for t in b-a for e in groups(t, 2)} or
                    any(sum(v in e for e in covered) != 4 for v in used)):
                raise AssertionError("Unexpected four-triangle exchange.")
            graph[a].add(b)
            graph[b].add(a)
    return graph


def shortest(graph, source):
    todo = [source]
    dist, ways = {source: 0}, {source: 1}
    for v in todo:
        for w in graph[v]:
            if w not in dist:
                dist[w] = dist[v]+1
                ways[w] = 0
                todo.append(w)
            if dist[w] == dist[v]+1:
                ways[w] += ways[v]
    return {v: (dist[v], ways[v]) for v in dist}


class PinchedGateTests(unittest.TestCase):
    def test_surfaces_and_markings(self):
        for faces in (TORUS, PINCH):
            self.assertEqual(Counter(e for t in faces for e in groups(t, 2)),
                             Counter(dict.fromkeys(EDGES, 2)))
            links, dual = decompose(faces)
            self.assertTrue(consistent(dual))
            self.assertEqual(consistent(dual, coloring=True), faces == TORUS)
            self.assertEqual(len(list(components(dual))), 1)
            singular = {i: {"".join(sorted(s)) for s in link}
                        for i, link in links.items() if len(link) > 1}
            self.assertEqual(singular, {} if faces == TORUS else
                             {"5": {"137", "248"}, "6": {"138", "247"}})
            zero, red, blue, both = normalized_marks(faces)
            self.assertFalse(zero)
            self.assertEqual(red ^ blue, both)
            if faces == TORUS:
                self.assertEqual(red, set("24 26 28 38 45 58".split()))
                self.assertEqual(blue, set("24 25 27 37 46 67".split()))
            for u, v in product([zero, red, blue, both], repeat=2):
                hits = {t for t in faces if t[:2] in u and t[1:] in v}
                self.assertEqual(len(hits) % 2, bool(faces == TORUS and u and v and u != v))
                if faces == TORUS and (u, v) == (red, blue):
                    self.assertEqual(hits, {"246"})

    def test_slot_tables(self):
        a, b = slots(TORUS), slots(PINCH)
        self.assertEqual(a, b)
        for edge in groups(LABELS, 2):
            self.assertEqual(sum(v for key, v in a.items() if key[0] == edge), 86400)

    def test_all_labeled_designs(self):
        self.assertEqual(Counter(map(classify, designs(groups("1234567", 2)))),
                         {(((7, 14),), True): 120})
        census = list(designs(EDGES))
        self.assertEqual(len(set(census)), len(census))
        types = {b: classify(b) for b in census}
        self.assertEqual(Counter(types.values()), {
            (((8, 16),), True): 12,
            (((10, 16),), True): 48,
            (((4, 4), (8, 12)), True): 16,
        })
        tori = {b for b in census if types[b] == (((8, 16),), True)}
        connected = {b for b in census if len(types[b][0]) == 1}
        graph = moves(connected)
        rings = list(components(graph))
        self.assertEqual(sorted(map(len, rings)), [20]*3)
        full = moves(census)
        self.assertEqual(len(shortest(full, TORUS)), 76)
        for ring in rings:
            tips = ring & tori
            self.assertEqual(len(tips), 4)
            sides = defaultdict(set)
            for b in ring-tips:
                self.assertEqual(len(graph[b] & tips), 2)
                sides[frozenset(graph[b] & tips)].add(b)
            self.assertEqual(len(sides), 4)
            for pair, middle in sides.items():
                self.assertEqual(len(middle), 4)
                for b in middle:
                    self.assertEqual(len(graph[b] & middle), 2)
                    self.assertEqual(len(graph[b]), 4)
            for b in tips:
                self.assertEqual(len(graph[b]), 8)
                target = frozenset(CELLS-b)
                self.assertIn(target, tips)
                self.assertEqual(shortest(graph, b)[target], (4, 32))
                self.assertEqual(shortest(full, b)[target], (4, 96))


if __name__ == "__main__":
    unittest.main()
