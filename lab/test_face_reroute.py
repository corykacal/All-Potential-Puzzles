"""Legal adjacent swaps of shortest gate words. See research/spaces/face_reroute.md.

Run with -B and optionally --full for all ordered pairs of seven-switch words.
"""

from collections import Counter
from itertools import combinations, permutations
import sys
import unittest

if __package__:
    from . import face_gate
else:
    import face_gate


def top_faces(k, parity):
    """Read the restrictions in the same generated bank used by the puzzle."""
    data = face_gate.tight(k, parity)
    gate = data["vertices"]
    blocked = {tuple(group[:-1]) for group in data["forbidden"] if len(group) == k+2}
    return [frozenset(s) for s in combinations(range(1, gate), k+1) if s not in blocked]


def swap_graph(labels, permitted):
    words = {}
    for perm in permutations(labels + "G"):
        if permitted(frozenset(perm[:perm.index("G")])):
            words["".join(perm)] = len(words)
    graph = [[] for _ in words]
    for w, i in words.items():
        for a in range(len(w)-1):
            v = w[:a] + w[a+1] + w[a] + w[a+2:]
            if v in words:
                graph[i].append(words[v])
    return words, graph


def bfs(graph, start):
    queue = [start]
    distance, paths = [-1]*len(graph), [0]*len(graph)
    distance[start], paths[start] = 0, 1
    for i in queue:
        for j in graph[i]:
            if distance[j] == -1:
                distance[j] = distance[i]+1
                queue.append(j)
            if distance[j] == distance[i]+1:
                paths[j] += paths[i]
    return distance, paths


def signed_pairs(word):
    """One bit per pair, recording which label comes first."""
    return sum(1 << i for i, (x, y) in enumerate(combinations(sorted(word), 2))
               if word.index(x) < word.index(y))


def seven(parity, minimum=1):
    tops = {frozenset(map(str, face)) for face in top_faces(2, parity)}
    return swap_graph("123456", lambda s: minimum <= len(s) <= 2 or s in tops)


def cost_to_gate_slot(k, parity, fillers):
    """Try every destination prefix, preserving both internal orders."""
    d = k+1
    x = [2, 4] + list(range(5, 2*d, 2))
    y = [1, 3] + list(range(6, 2*d+1, 2))
    extra = list(range(2*d+1, 2*d+1+fillers))
    numbered = x + extra + y
    code = signed_pairs(x[:-1] + [0, x[-1]] + extra + y)

    def cost(face):
        w = [i for i in numbered if i in face] + [0] + [i for i in numbered if i not in face]
        return (signed_pairs(w) ^ code).bit_count()

    return min(map(cost, top_faces(k, parity)))


class FaceRerouteTests(unittest.TestCase):
    def test_seven_switch_challenges(self):
        for parity in (0, 1):
            words, graph = seven(parity)
            self.assertEqual(len(words), 1728)
            dist, ways = bfs(graph, words["24G5136"])
            self.assertNotIn(-1, dist)
            self.assertEqual(max(dist), 19+parity)
            end = words["25G4136"]
            self.assertEqual((dist[end], ways[end]), (3, 2-parity))
            self.assertEqual(min(dist[i] for w, i in words.items() if w[3] == "G"),
                             (1, 4)[parity])
            limited, restricted = seven(parity, minimum=2)
            dist, ways = bfs(restricted, limited["13G5246"])
            end = limited["15G3246"]
            self.assertEqual((dist[end], ways[end]), ((3, 9)[parity], 1))

    def test_delay_bound(self):
        for k in range(2, 7):
            for m in (0, 2, 9):
                self.assertEqual(cost_to_gate_slot(k, 0, m), 1)
                self.assertEqual(cost_to_gate_slot(k, 1, m), k+2+m)

    def test_peak_removal_on_all_four_number_boards(self):
        # Compare each board to the board of all cliques of its graph.
        # This includes disconnected boards and missing triangles.
        labels = "1234"
        candidates = [frozenset(s) for r in range(2, 5) for s in combinations(labels, r)]
        singletons = {frozenset(x) for x in labels}
        completions = {}
        boards = 0
        for mask in range(1 << len(candidates)):
            faces = singletons.union(f for i, f in enumerate(candidates) if (mask >> i) & 1)
            if any(f - {v} not in faces for f in faces if len(f) > 1 for v in f):
                continue
            boards += 1
            pairs = frozenset(f for f in faces if len(f) == 2)
            if pairs not in completions:
                def clique(s):
                    return s and all(frozenset(p) in pairs for p in combinations(s, 2))
                full, graph = swap_graph(labels, clique)
                completions[pairs] = full, [bfs(graph, i)[0] for i in range(len(full))]
            full, table = completions[pairs]
            words, graph = swap_graph(labels, faces.__contains__)
            ids = [full[w] for w in words]
            for i, source in enumerate(ids):
                self.assertEqual(bfs(graph, i)[0], [table[source][j] for j in ids])
        self.assertEqual((boards, len(completions)), (114, 64))

    def test_swap_distances(self):
        # In quick mode compare BFS to inversion distances from shared starts.
        histograms = []
        for parity in (0, 1):
            words, graph = seven(parity)
            code = [signed_pairs(w) for w in words]
            slots = [w.index("G")+1 for w in words]
            hist = Counter()
            starts = range(len(words)) if FULL else [words[w] for w in
                                                     ("1G23456", "24G5136", "123G456")]
            for i in starts:
                dist = bfs(graph, i)[0]
                self.assertEqual(dist, [(code[i] ^ x).bit_count() for x in code])
                hist.update((slots[i], j, d) for j, d in zip(slots, dist))
            if FULL:
                self.assertEqual(max(d for _, _, d in hist), 20)
                self.assertEqual(sum(hist.values()), 1728**2)
            histograms.append(hist)
        if FULL:
            self.assertEqual(*histograms)


FULL = False
if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()
