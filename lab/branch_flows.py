"""Incidence excess and odd torsion. See research/boards/branch_flows.md."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd


def connected_scores(cost):
    """Euler tours, numbering vertices in order of first appearance."""
    def walk(x, largest, left):
        if left == 1:
            if x:
                score[0, x] += 1
                yield tuple(sorted((a, b, w) for (a, b), w in score.items() if w))
                score[0, x] -= 1
            return
        for y in range(largest+2):
            if y != x:
                e = min(x, y), max(x, y)
                score[e] += 1
                yield from walk(y, max(y, largest), left-1)
                score[e] -= 1
    score = Counter()
    return set(walk(0, 0, cost))


def score_graphs(cost, least=3):
    for i in range(least, cost+1):
        if 0 < cost-i < i:
            continue
        for part in connected_scores(i):
            if i == cost:
                yield part
            else:
                offset = max(b for _, b, _ in part)+1
                for more in score_graphs(cost-i, i):
                    yield part + tuple((a+offset, b+offset, w) for a, b, w in more)


def tree_side(tree, x, y):
    side = {x}
    before = 0
    while len(side) != before:
        before = len(side)
        for a, b, _ in tree:
            if (a, b) != (x, y) and (a in side or b in side):
                side.update((a, b))
    return side


def forest_tests(graph, recover=False):
    """Chord variables and all distinct cut conditions."""
    parent = list(range(1+max(b for _, b, _ in graph)))

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    tree, chords = [], []
    for a, b, w in sorted(graph, key=lambda e: -e[2]):
        if root(a) == root(b):
            chords.append((a, b, w))
        else:
            tree.append((a, b, w))
            parent[root(a)] = root(b)
    if recover:
        return tree, chords
    tests = {}
    for i, (_, _, w) in enumerate(chords):
        tests[tuple(int(i == j) for j in range(len(chords)))] = 2+w
    for x, y, w in tree:
        side = tree_side(tree, x, y)
        coeff = tuple(int(a in side)-int(b in side) for a, b, _ in chords)
        if not any(coeff):
            return None
        coeff = max(coeff, tuple(-i for i in coeff))
        if coeff in tests and tests[coeff] != w+2:
            return None
        tests[coeff] = w+2
    return tuple(sorted(tests.items()))


def catalogs(cost):
    return {t for g in score_graphs(cost) if (t := forest_tests(g))}

@lru_cache(None)
def rows(k, weight):
    if not k:
        return ((),) if weight == 0 else ()
    return tuple((a,)+b for a in range(-weight, weight+1)
                 for b in rows(k-1, weight-abs(a)))


def matrices(tests, k):
    r = len(tests[0][0])
    checks = [[] for _ in range(r)]
    lengths = [0]*r
    for coeff, norm in tests:
        active = [i for i, c in enumerate(coeff) if c]
        if len(active) == 1:
            lengths[active[0]] = norm
        else:
            checks[max(active)].append(([(i, coeff[i]) for i in active], norm))

    def visit(partial, tied, zero):
        t = len(partial)
        if t == r:
            if not zero:
                yield tuple(partial)
            return
        for row in rows(k, lengths[t]):
            # Normalize the first nonzero entry of each column to positive.
            # Order columns by decreasing lexicographic order.
            if any(row[j] < 0 for j in zero):
                continue
            if any(row[j] < row[j+1] for j in tied):
                continue
            partial.append(row)
            if all(sum(abs(sum(c*partial[i][j] for i, c in coeff))
                       for j in range(k)) == w for coeff, w in checks[t]):
                yield from visit(partial, [j for j in tied if row[j] == row[j+1]],
                                 [j for j in zero if not row[j]])
            partial.pop()
    yield from visit([], range(k-1), range(k))


def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    if len(a) == 2:
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    return sum((-1)**j*x*det(tuple(b[:j]+b[j+1:] for b in a[1:]))
               for j, x in enumerate(a[0]) if x)


def odd_exponent(a):
    """Odd part of the largest Smith factor, or zero for rank deficiency."""
    k = len(a[0])
    index = gcd(*(det(b) for b in combinations(a, k)))
    if index == 0:
        return 0
    prev = 0
    for b in combinations(a, k-1):
        for j in range(k):
            prev = gcd(prev, det(tuple(row[:j]+row[j+1:] for row in b)))
            if prev == 1:
                break
        if prev == 1:
            break
    exponent = index//prev
    return exponent//(exponent & -exponent)

def census(cost):
    """For each nontrivial odd exponent return a witnessing system and chord matrix."""
    if type(cost) is not int or cost < 0:
        raise ValueError("The budget must be a nonnegative integer")
    records = {}
    for tests in sorted(catalogs(cost)):
        for k in range(1, len(tests[0][0])+1):
            for a in matrices(tests, k):
                exponent = odd_exponent(a)
                if exponent > 1:
                    records.setdefault(exponent, (tests, a))
    return records


def flow_example(cost, exponent):
    """Recover a simple graph with a vector of signed flows on every edge."""
    tests, matrix = census(cost)[exponent]
    graph = next(g for g in sorted(score_graphs(cost)) if forest_tests(g) == tests)
    tree, chords = forest_tests(graph, recover=True)
    result = {edge[:2]: row for edge, row in zip(chords, matrix, strict=True)}
    for x, y, _ in tree:
        side = tree_side(tree, x, y)
        # All edges have the lower endpoint as their tail.
        result[x, y] = tuple(sum((int(b in side)-int(a in side))*v[i]
                                 for (a, b, _), v in zip(chords, matrix, strict=True))
                             for i in range(len(matrix[0])))
    return result


def triangulate(flow):
    """One oriented patch per column, with no change to the edge charges."""
    if not flow:
        return []
    size = len(next(iter(flow.values())))
    if not size or any(not (0 <= a < b) or len(row) != size for (a, b), row in flow.items()):
        raise ValueError("Use increasing nonnegative edge pairs of a common dimension")
    fresh = max(b for a, b in flow)+1
    patches = []
    for j in range(size):
        arcs = Counter()
        for (a, b), v in flow.items():
            x = v[j]
            if type(x) is not int:
                raise ValueError("Require integral flows")
            if x:
                arcs[(a, b) if x > 0 else (b, a)] += abs(x)
        if not arcs or any(sum(n*((a == v)-(b == v)) for (a, b), n in arcs.items())
                           for v in {i for e in arcs for i in e}):
            raise ValueError("Each column must be a nonzero circulation")
        patch = []
        port = None
        while arcs:
            path = [min(arcs)[0]]
            while True:
                y = min(b for a, b in arcs if a == path[-1])
                if y in path:
                    rim = path[path.index(y):]
                    break
                path.append(y)
            cap = []
            for x, y in zip(rim, rim[1:]+rim[:1]):
                cap.append((x, y, fresh))
                arcs[x, y] -= 1
                if not arcs[x, y]:
                    del arcs[x, y]
            fresh += 1
            if not arcs and port is None:
                patch.extend(cap)
                break
            # Refine one fan triangle twice to expose a private triangular hole.
            x, y, z = cap.pop()
            u, v = fresh, fresh+1
            fresh += 2
            patch.extend(cap)
            patch.extend([(x, y, u), (z, x, u), (y, z, v), (u, y, v)])
            if port is None:
                port = (z, u, v)
                continue
            # Bridge two holes. If more rims remain, open the next hole
            # in one of these all-private bridge triangles.
            a, b = port, (z, v, u)
            for i in range(3):
                r = (i+1) % 3
                patch.extend([(a[i], a[r], b[r]), (a[i], b[r], b[i])])
            port = patch.pop() if arcs else None
        patches.append(patch)
    return patches


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, nargs='?', default=8)
    args = parser.parse_args()
    for budget in range(3, args.limit+1):
        print(budget, sorted(census(budget)))
