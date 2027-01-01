"""Independent replay of the weighted triangle in universal_realization.md."""
from collections import Counter
from heapq import heappush, heappop
from itertools import combinations, permutations
import unittest

if __package__:
    from .face_atlas import faces
    from .test_face_atlas import betti
else:
    from face_atlas import faces
    from test_face_atlas import betti


STATIONS = [tuple(range(5*i+1, 5*i+6)) for i in range(3)]
PAIRS = list(combinations(range(3), 2))
TYPES = (((1,4),(2,3),(1,5),(3,5)), ((1,3),(2,4),(1,5),(3,5)))


def board(choice):
    roads = {}
    generators = STATIONS.copy()
    links = []
    for index, (start, finish) in enumerate(PAIRS):
        middle = 3-start-finish
        for offset, path in enumerate(((start, finish), (start, middle, finish))):
            first = len(roads)+16
            for u, v in zip(path, path[1:]):
                roads[len(roads)+16] = tuple(sorted((u, v)))
            last = len(roads)+15
            generators.extend((t,t+1) for t in range(first, last))
            kind = (choice >> (2*index+offset)) & 1
            generators.extend((5*start+u, 5*start+v, first) for u,v in TYPES[kind])
            generators.append((last, STATIONS[finish][0]))
            links.append((set(STATIONS[start]),first,kind))
    full = faces([(*g,25) for g in generators] + [(25,26),(26,27),(25,27)])
    full.remove(frozenset())
    return full, roads, links


def packed(s):
    return sum(1 << (i-1) for i in s)


def neighbors(full):
    masks = set(map(packed,full))
    return {s: [(s^b,b.bit_length()) for b in (1<<i for i in range(27)) if s^b in masks]
            for s in masks}


def shortest(graph, start, goal, cost):
    todo = [(0,start)]
    dist, ways = {start:0}, {start:1}
    while todo:
        d, s = heappop(todo)
        if d != dist[s]:
            continue
        if s == goal:
            return d,ways[s]
        for t,i in graph[s]:
            v = d+cost[i]
            if t not in dist or v < dist[t]:
                dist[t], ways[t] = v,ways[s]
                heappush(todo,(v,t))
            elif v == dist[t]:
                ways[t] += ways[s]
    raise AssertionError("station unreachable")


class UniversalTests(unittest.TestCase):
    def test_every_route_assignment(self):
        for choice in range(64):
            full, roads, links = board(choice)
            self.assertEqual(Counter(map(len, full)), dict(enumerate([27,96,123,69,18,3],1)))
            self.assertEqual(betti(full), (1,1))
            for a,v,kind in links:
                link = {f for f in full if f <= a and f | {v} in full}
                self.assertEqual(betti(link), ((1,), (2,1))[kind])
            graph = neighbors(full)
            for i,j in PAIRS:
                for price in (1,2,3):
                    # Double all costs so no rounding enters a tie.
                    cost = [2]*28
                    cost[25] = 2*(price+2)
                    for vertex, edge in roads.items():
                        cost[vertex] = price if edge == (i,j) else 1
                    answer = shortest(graph, packed(STATIONS[i]), packed(STATIONS[j]), cost)
                    self.assertEqual(answer,(20+2*min(price,2),8064 if price==2 else 4032))

    def test_gate_prefixes(self):
        histograms = []
        for edges in TYPES:
            ok = faces(edges) - {frozenset()}
            wins = [w for w in permutations(range(6)) if frozenset(w[:w.index(0)]) in ok]
            self.assertEqual(len(wins),168)
            histograms.append(Counter((i,w.index(i),w.index(0))
                                      for w in wins for i in range(1,6)))
        self.assertEqual(*histograms)


if __name__ == "__main__":
    unittest.main()
