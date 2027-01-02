"""Independent gate-puzzle checks for research/spaces/face_gate.md.

Run with -B and optionally --full for the inverse census on six numbers.
The gate is bit zero. Words list the single-bit masks toggled in order.
"""

from collections import Counter
from itertools import accumulate, combinations, permutations
from operator import xor
import sys
import unittest


GATE = 1
NUMBERS = tuple(1 << i for i in range(1, 7))
BITS = (GATE,) + NUMBERS
GOAL = sum(NUMBERS)


def cycle(*labels):
    return {(1 << i) | (1 << j) for i, j in zip(labels, labels[1:] + labels[:1])}


RING = cycle(1, 2, 3, 4, 5, 6)
SPLIT = cycle(1, 2, 3) | cycle(4, 5, 6)


def board(edges):
    # Hollow triangles. Even three pairwise compatible numbers cannot
    # coexist with the gate unless the rules explicitly allow a triple.
    states = {s for s in range(1, 128)
              if not (s & GATE) or s.bit_count() <= 2 or (s ^ GATE) in edges}
    return {s: tuple(s ^ b for b in BITS if s ^ b in states) for s in states}


def distances(graph, start):
    queue = [start]
    dist = {start: 0}
    for s in queue:
        for t in graph[s]:
            if t not in dist:
                dist[t] = dist[s] + 1
                queue.append(t)
    return dist


def histories(graph):
    # Start and finish differ in every bit. A seven-move solution is
    # optimal, and every such solution is one of these 7! permutations.
    out = {}
    for word in permutations(BITS):
        route = tuple(accumulate(word, xor, initial=GATE))
        if all(s in graph for s in route):
            out[word] = route
    return out


def swap_graph(words):
    graph = {}
    for word in words:
        neighbors = []
        for i in range(len(word) - 1):
            other = word[:i] + (word[i+1], word[i]) + word[i+2:]
            if other in words:
                neighbors.append(other)
        graph[word] = neighbors
    return graph


def component_sizes(graph):
    rest = set(graph)
    sizes = []
    while rest:
        reached = distances(graph, next(iter(rest)))
        sizes.append(len(reached))
        rest.difference_update(reached)
    return tuple(sorted(sizes))


def role(graph, s):
    return bool(s & GATE), (s & GOAL).bit_count(), len(graph[s])


def profile(graph, records):
    # Joint law, for each labeled control, of its flip time and the full
    # sequence of gate bits, occupancies and available move counts.
    counts = Counter()
    for word, route in records.items():
        roles = tuple(role(graph, s) for s in route)
        for i, bit in enumerate(word, 1):
            counts[bit, i, roles] += 1
    return counts


def cubical_invariants(graph):
    """Cell counts and Betti numbers over F2 for the filled interval cubes."""
    cells = [[] for _ in BITS]
    for low in graph:
        for high in graph:
            if low & high == low:
                cells[(low ^ high).bit_count()].append((low, high))
    while not cells[-1]:
        cells.pop()
    ranks = [0]
    for smaller, larger in zip(cells, cells[1:]):
        rows = {cell: 1 << i for i, cell in enumerate(smaller)}
        pivots = {}
        for low, high in larger:
            boundary = 0
            for bit in BITS:
                if (low ^ high) & bit:
                    boundary ^= rows[low | bit, high] ^ rows[low, high ^ bit]
            while boundary:
                pivot = boundary.bit_length()
                if pivot not in pivots:
                    pivots[pivot] = boundary
                    break
                boundary ^= pivots[pivot]
        ranks.append(len(pivots))
    ranks.append(0)
    counts = tuple(map(len, cells))
    return counts, tuple(c - ranks[i] - ranks[i+1] for i, c in enumerate(counts))


class FaceGateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graphs = [board(edges) for edges in (RING, SPLIT)]
        cls.records = [histories(graph) for graph in cls.graphs]

    def test_pairs_distances_and_occupancy(self):
        distributions = []
        for graph, records in zip(self.graphs, self.records):
            self.assertEqual(len(graph), 76)
            self.assertTrue(all(x | y in graph for x, y in combinations(BITS, 2)))
            self.assertEqual({s for route in records.values() for s in route}, set(graph))
            pairs = Counter()
            for s in graph:
                d = distances(graph, s)
                self.assertEqual(d, {t: (s ^ t).bit_count() for t in graph})
                for t in graph:
                    pairs[role(graph, s), role(graph, t), d[t]] += 1
            distributions.append(pairs)
        self.assertEqual(*distributions)

    def test_single_control_and_precedence(self):
        self.assertEqual(*(profile(g, r) for g, r in zip(self.graphs, self.records)))
        for records in self.records:
            self.assertEqual(len(records), 1008)
            self.assertEqual(Counter(w.index(GATE) + 1 for w in records), {2: 720, 3: 288})
            for x in NUMBERS:
                self.assertEqual([sum(w[i] == x for w in records) for i in range(7)],
                                 [168, 48, 120, 168, 168, 168, 168])
            for x, y in combinations(NUMBERS, 2):
                self.assertEqual(sum(w.index(x) < w.index(y) for w in records), 504)
        # Two labeled controls observed together can distinguish the boards.
        self.assertEqual([sum({w[0], w[1]} == {1 << 3, 1 << 4} for w in r)
                          for r in self.records], [48, 0])

    def test_swap_components(self):
        for records, expected in zip(self.records, [(1008,), (504, 504)]):
            graph = swap_graph(records)
            self.assertEqual(Counter(map(len, graph.values())), {4: 432, 5: 576})
            self.assertEqual(component_sizes(graph), expected)

    def test_filled_motion_spaces(self):
        for graph, expected in zip(self.graphs, [(1, 0, 1), (1, 1, 2)]):
            cells, betti = cubical_invariants(graph)
            self.assertEqual(cells, (76, 216, 243, 140, 45, 6))
            self.assertEqual(betti, expected + (0, 0, 0))

    def test_inverse_census(self):
        # A gate-on triple would allow a fourth-position gate flip. Thus
        # candidate complexes with this profile have only vertices and edges.
        # Each edge contributes 4! extra first moves at each endpoint, so
        # degree two is necessary. Check surviving profiles directly.
        # The quick regression fixes the two paths 1-2-3 and 4-5-6.
        required = set() if FULL else RING & SPLIT
        possible = sorted({x | y for x, y in combinations(NUMBERS, 2)} - required)
        target = profile(self.graphs[0], self.records[0])
        checked = 0
        outcomes = Counter()
        for count in range(len(possible) + 1):
            for added in combinations(possible, count):
                edges = required.union(added)
                checked += 1
                if any(sum(bool(e & v) for e in edges) != 2 for v in NUMBERS):
                    continue
                graph = board(edges)
                records = histories(graph)
                self.assertEqual(profile(graph, records), target)
                outcomes[component_sizes(swap_graph(records))] += 1
        self.assertEqual(checked, 32768 if FULL else 2048)
        self.assertEqual(outcomes, {(1008,): 60, (504, 504): 10} if FULL else
                         {(1008,): 2, (504, 504): 1})


FULL = False
if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()
