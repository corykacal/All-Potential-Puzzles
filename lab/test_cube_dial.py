"""Finite checks of research/spaces/cube_dial.md. No external packages or output files."""

from collections import defaultdict
from itertools import combinations, product
from math import gcd


def panel(r):
    """Return all permanent faces, the optional faces, and two score vectors."""
    n = 3*r + 21
    vertices = range(n)
    slots = [tuple(range(18+t*(r+1), 18+(t+1)*(r+1))) for t in range(3)]
    hubs = (3, 4, 5)
    triangles = set()

    def add(a, b, c):
        face = tuple(sorted((a, b, c)))
        assert len(set(face)) == 3 and face not in triangles
        triangles.add(face)

    def copy(a, b, u, v):
        add(0, a, u)
        add(0, b, v)
        add(a, b, u)
        add(u, b, v)

    for t in reversed(range(3)):
        line, h = slots[t], hubs[t]
        source = (1, 2) if t == 2 else (slots[t+1][r], hubs[t+1])
        for s in (6+4*t, 8+4*t):
            copy(*source, s, s+1)
        if t == 0:
            copy(1, 2, line[0], h)
        else:
            add(0, line[0], h)
        for i in range(r):
            s = 6+4*t + 2*(i % 2)
            copy(s, s+1, line[i+1], line[i])
            add(line[i+1], line[i], h)

    for t, h in enumerate(hubs):
        for v in slots[(t+1) % 3][:-1]:
            add(0, h, v)
            for u in slots[t][:-1]:
                add(u, h, v)

    optional = list(product(*(line[:-1] for line in slots)))
    edges = {(0, v) for v in vertices if v}
    edges.add((1, 2))
    edges.update(e for face in triangles for e in combinations(face, 2))
    assert all(e in edges for face in optional for e in combinations(face, 2))

    up, down = [0]*n, [0]*n
    for line, stride in zip(slots, (r*r, r, 1)):
        for j, v in enumerate(line[:-1]):
            up[v] = r**3 - (r-1-j)*stride
            down[v] = r**3 - j*stride
    return vertices, slots, edges, triangles, optional, up, down


def eliminate(edges, triangles):
    """Recover a one-generator presentation directly from unordered faces."""
    exponents = {e: 0 for e in edges if 0 in e}
    exponents[1, 2] = 1
    remaining = triangles.copy()
    while remaining:
        before = len(remaining)
        for a, b, c in tuple(remaining):
            cycle = {(a, b): 1, (b, c): 1, (a, c): -1}
            missing = cycle.keys() - exponents.keys()
            assert missing
            if len(missing) == 1:
                e = missing.pop()
                exponents[e] = -cycle[e] * sum(
                    sign*exponents[f] for f, sign in cycle.items() if f != e
                )
                remaining.remove((a, b, c))
        assert len(remaining) < before
    assert exponents.keys() == edges
    return exponents


def check_fixed(r, vertices, slots, edges, all_faces):
    """Build class tests and compare admitted pairs and triples on all vertices."""
    role = list(vertices)
    axis, index = {}, {}
    for t, line in enumerate(slots):
        for i, v in enumerate(line):
            axis[v], index[v] = t, i
            if 0 < i < r:
                role[v] = len(vertices)+4*t+i % 4
    classes = sorted(set(role))
    assert len(classes) <= 36
    rows = [([1]*len(vertices), 3)]

    def masks(faces):
        return {frozenset(role[v] for v in f) for f in faces}

    pairs, triples = masks(edges), masks(all_faces)
    for a in classes:
        rows.append(([int(t == a) for t in role], 1))
        rows.append(([3 if t == a else int({a, t} not in pairs) for t in role], 3))
    for pair in pairs:
        rows.append(([2 if t in pair else int(pair | {t} not in triples) for t in role], 4))
    gaps = defaultdict(set)
    for a, b in edges:
        if a in axis and axis.get(b) == axis[a]:
            gaps[role[a], role[b]].add(index[b]-index[a])
    assert len(gaps) <= 18
    for (a, b), diffs in gaps.items():
        assert diffs == {1} and (b, a) not in gaps
        for sign in (-1, 1):
            row = [0]*len(vertices)
            for v, i in index.items():
                if role[v] in (a, b):
                    row[v] = r+1 + (sign if role[v] == b else -sign)*i
            rows.append((row, 2*(r+1)+sign))
    assert len(rows) <= 739
    for a, b in combinations(vertices, 2):
        ok = all(w[a]+w[b] <= cap for w, cap in rows)
        assert ok == ((a, b) in edges)
    for a, b, c in combinations(vertices, 3):
        ok = all(w[a]+w[b]+w[c] <= cap for w, cap in rows)
        assert ok == ((a, b, c) in all_faces)


def check(r):
    vertices, slots, edges, faces, optional, up, down = panel(r)
    check_fixed(r, vertices, slots, edges, faces.union(optional))
    ex = eliminate(edges, faces)
    M = r**3
    for w in (up, down):
        assert min(w) == 0 and max(w) == M
        assert all(sum(w[v] for v in f) <= 2*M for f in edges | faces)
    orders = []
    for m, (a, b, c) in enumerate(optional, 1):
        assert up[a]+up[b]+up[c] == 2*M+m
        assert down[a]+down[b]+down[c] == 3*M+1-m
        orders.append(ex[a, b]+ex[b, c]-ex[a, c])
    assert orders == list(range(1, M+1))
    if r <= 4:
        for start, stop in product(range(M+1), repeat=2):
            selected = [f for f in optional if sum(up[v] for v in f) <= 2*M+stop
                        and sum(down[v] for v in f) <= 3*M-start]
            assert selected == optional[start:stop]
            assert gcd(*orders[start:stop]) == (0 if start >= stop else
                                                 stop if start+1 == stop else 1)


def test_cube_dial():
    for r in range(1, 9):
        check(r)


if __name__ == "__main__":
    test_cube_dial()
    print("Cube dial OK for radices 1..8, all cap pairs through radix 4")
