"""Weighted order solver and independent tests for research/tilt/chain_order.md."""
from itertools import combinations, product
from unittest import TestCase, main

if __package__:
    from .tilt_chain import periodic
else:
    from tilt_chain import periodic


def intercept(word):
    """Exact eventual intercept in O(d + m 2**m) arithmetic operations."""
    if not word:
        raise ValueError("Expected a nonempty word")
    letters = {a: j for j, a in enumerate(sorted(set(word)))}
    m = len(letters)
    last = {a: j for j, a in enumerate(word)}
    first = set()
    active = 0
    weights = [[0]*m for _ in range(m)]
    for j, (a, b) in enumerate(zip(word, word[1:])):
        if a not in first:
            first.add(a)
            active += 1
        if j == last[a]:
            active -= 1
        weights[letters[a]][letters[b]] += active
    outgoing = [[0]*(1 << m) for _ in range(m)]
    for a in range(m):
        for mask in range(1, 1 << m):
            low = mask & -mask
            outgoing[a][mask] = (outgoing[a][mask-low]
                                 + weights[a][low.bit_length()-1])
    best = [0]*(1 << m)
    for mask in range(1, 1 << m):
        best[mask] = min(best[mask ^ (1 << a)] + outgoing[a][mask]
                         for a in range(m) if mask & (1 << a))
    return m + best[-1]


def mirrored_word(m, arcs):
    """Use one directed Euler circuit, rooted at 0. Vertices are 0,...,m-1."""
    adj = [[] for _ in range(m)]
    for u, v in arcs:
        adj[u].append(v)
    stack = [0]
    reverse = []
    while stack:
        if adj[stack[-1]]:
            stack.append(adj[stack[-1]].pop())
        else:
            reverse.append(stack.pop())
    circuit = reverse[::-1]
    if (len(circuit) != len(arcs)+1 or circuit[-1] != 0
            or set(circuit) != set(range(m))
            or sorted(zip(circuit, circuit[1:])) != sorted(arcs)):
        raise ValueError("Expected a connected Eulerian digraph")
    left = list(range(1, m))
    return ''.join(chr(65+i) for i in left + circuit + left[::-1])


def minimum_arc_deletion(m, arcs):
    """Independent oracle. Delete arc subsets and peel sources, no orders."""
    for size in range(len(arcs)+1):
        for kept in combinations(arcs, len(arcs)-size):
            indegree = [0]*m
            adj = [[] for _ in range(m)]
            for u, v in kept:
                adj[u].append(v)
                indegree[v] += 1
            stack = [u for u in range(m) if not indegree[u]]
            while stack:
                for v in adj[stack.pop()]:
                    indegree[v] -= 1
                    if not indegree[v]:
                        stack.append(v)
            if not any(indegree):
                return size
    raise AssertionError("Deleting every arc must suffice")


class ChainOrder(TestCase):
    def test_periodic_comparison(self):
        # Include equal adjacent letters, for which diagonal weights count.
        for d in range(1, 8):
            for letters in product("XYZ", repeat=d):
                word = ''.join(letters)
                self.assertEqual(intercept(word), periodic(word, 0)[0], word)
        with self.assertRaises(ValueError):
            intercept("")

    def test_mirrored_tour(self):
        for m, total in ((2, 1), (3, 6), (4, 118)):
            pairs = [(u, v) for u in range(m) for v in range(m) if u != v]
            checked = 0
            for mask in range(1, 1 << len(pairs)):
                arcs = [e for j, e in enumerate(pairs) if mask >> j & 1]
                balance = [0]*m
                for u, v in arcs:
                    balance[u] -= 1
                    balance[v] += 1
                if any(balance):
                    continue
                reached = {0}
                for _ in range(m-1):
                    reached.update({v for u, v in arcs if u in reached})
                if len(reached) < m:
                    continue
                checked += 1
                word = mirrored_word(m, arcs)
                self.assertEqual(len(word), len(arcs) + 2*m - 1)
                self.assertTrue(all(a != b for a, b in zip(word, word[1:])))
                expected = m*(m+1)//2 + m*minimum_arc_deletion(m, arcs)
                self.assertEqual(intercept(word), expected, word)
                self.assertEqual(periodic(word, 0)[0], expected, word)
            self.assertEqual(checked, total)


if __name__ == "__main__":
    main()
