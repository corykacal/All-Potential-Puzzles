"""Three disks with a marked loop of order seven and a small lower-bound search.

The search uses lab/branch_flows.py to enumerate candidate boundary matrices.
See research/spaces/order_seven.md for the argument justifying the disk restrictions.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

if __package__:
    from . import branch_flows as branch
else:
    import branch_flows as branch


P, Q, R = (0, 1, 2), (0, 3, 4), (0, 5, 6)
# A support passes a row if the sum of participating weights is at most cap.
ROWS = tuple((tuple(map(int, digits)), cap) for digits, cap in (
    ("530264001", 11), ("312005694", 12), ("426501103", 11),
    ("041305256", 11), ("034051312", 9), ("110320320", 6),
))

# Boundary labels in cyclic order, then interior labels, then local triangles.
DISKS = (
    (P + R, (),
     ((0, 1, 5), (3, 4, 2), (1, 4, 5), (1, 2, 4))),
    (P + (0, 4, 3)*2, (7,),
     ((6, 9, 5), (3, 4, 2), (6, 7, 9), (1, 7, 8), (1, 9, 7),
      (0, 1, 8), (2, 5, 9), (2, 4, 5), (1, 2, 9))),
    (P + (0, 6, 5) + Q + (0, 6, 5), (8,),
     ((1, 2, 12), (0, 1, 12), (6, 7, 5), (2, 4, 12), (3, 4, 2), (7, 4, 5),
      (7, 12, 4), (9, 10, 8), (0, 12, 11), (7, 8, 12), (8, 10, 11), (8, 11, 12))),
)


def triangles():
    """Return three patches of oriented facets after identifying the rims."""
    return tuple(tuple(tuple((rim+inside)[i] for i in t) for t in faces)
                 for rim, inside, faces in DISKS)


@lru_cache(None)
def _matrices(tests):
    hits = []
    for k in range(1, len(tests[0][0])+1):
        for matrix in branch.matrices(tests, k):
            exponent = branch.odd_exponent(matrix)
            if exponent and exponent % 7 == 0:
                hits.append(matrix)
    return tuple(hits)


def candidate_flows(cost):
    """Restore every graph, including different graphs with equal cut tests."""
    for graph in sorted(branch.score_graphs(cost)):
        tests = branch.forest_tests(graph)
        if tests is None:
            continue
        for matrix in _matrices(tests):
            tree, chords = branch.forest_tests(graph, recover=True)
            flow = {e[:2]: row for e, row in zip(chords, matrix, strict=True)}
            for u, v, _ in tree:
                side = branch.tree_side(tree, u, v)
                flow[u, v] = tuple(sum((int(b in side)-int(a in side))*row[j]
                                       for (a, b, _), row in zip(chords, matrix))
                                   for j in range(len(matrix[0])))
            if any(sum(map(abs, flow[a, b])) != w+2 for a, b, w in graph):
                raise AssertionError("wrong cut recovery")
            yield flow


def _partitions(n, count):
    """Ordered nonnegative allocations of private vertices."""
    if count == 1:
        yield (n,)
        return
    for i in range(n+1):
        for rest in _partitions(n-i, count-1):
            yield (i,)+rest


def _capacity(need, vertices, count, high):
    """Return compulsory chord count and candidates, or None if impossible."""
    chords = set(combinations(sorted(vertices), 2)) - high
    ordinary = sum(need.values())-3+3*count
    owed = max(0, ordinary-count*len(vertices)-comb(count, 2))
    if owed > len(chords) or max(need.values()) > len(vertices)+count-2:
        return None
    return owed, chords


def _forced_cone(patches, allocation, requirements, h, high):
    # Every available chord must be used by a disk needing it.
    if sum(owed for owed, _ in requirements) != comb(h, 2)-len(high):
        return False
    for (need, vertices), count, (owed, _) in zip(patches, allocation, requirements):
        if count != 2 or owed or sum(need.values()) <= 3:
            continue
        for triple in combinations(sorted(vertices), 3):
            if sorted(need.get(e, 0) for e in combinations(triple, 2)) == [1, 2, 2]:
                return True
    return False


CASES = ((7, 8), (7, 9), (7, 10), (8, 9))


def census(cost, vertices=9):
    """Count candidates and exclusions using disk capacity in the small cases."""
    if (cost, vertices) not in CASES:
        raise ValueError("outside the small support census")
    counts = Counter()
    for flow in candidate_flows(cost):
        high = set(flow)
        h = max(v for u, v in high)+1
        k = len(next(iter(flow.values())))
        if not (k == 3 and len(high) == h+2):
            raise AssertionError("expected connected branch graph of rank three")
        reached = {0}
        while reached != set(range(h)):
            more = {v for edge in high if reached.intersection(edge) for v in edge}
            if not more - reached:
                raise AssertionError("disconnected branch graph")
            reached.update(more)
        counts['flows'] += 1
        patches = []
        for j in range(k):
            need = {e: abs(row[j]) for e, row in flow.items() if row[j]}
            patches.append((need, {v for e in need for v in e}))
        for allocation in _partitions(vertices-h, k):
            counts['allocations'] += 1
            parts = [_capacity(need, vs, n, high)
                     for (need, vs), n in zip(patches, allocation)]
            if None in parts:
                counts['local'] += 1
            elif any(sum(owed for owed, _ in sub) > len(set.union(*(c for _, c in sub)))
                     for size in range(2, k+1) for sub in combinations(parts, size)):
                counts['shared'] += 1
            elif _forced_cone(patches, allocation, parts, h, high):
                counts['cone'] += 1
            else:
                raise AssertionError(("unresolved", flow, allocation))
    return counts


if __name__ == "__main__":
    for patch in triangles():
        print(" ".join("".join(map(str, face)) for face in patch))
    for cost, vertices in CASES:
        print(cost, vertices, dict(census(cost, vertices)))
