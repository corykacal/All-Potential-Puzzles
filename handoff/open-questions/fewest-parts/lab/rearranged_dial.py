"""Digit-rearranged three-line dial: finite checks for research/spaces/rearranged_dial.md.

The housing is the three-line panel of research/spaces/cube_dial.md with line
lengths (rA, rB, rC) instead of one radix r. Only the two adjustable score rows
change: each line gets a bijection rho of its active indices and a position
stride. The fixed rows, the faces and the powers are those of the cube dial.
Plain python3, no external packages.
"""

from collections import defaultdict
from itertools import combinations, product
from math import gcd


def panel(lengths):
    """All permanent faces, the optional faces (in A,B,C index order), edges."""
    rA, rB, rC = lengths
    starts, v = [], 18
    for rt in lengths:
        starts.append(v)
        v += rt + 1
    n = v
    slots = [tuple(range(s, s + rt + 1)) for s, rt in zip(starts, lengths)]
    hubs = (3, 4, 5)
    triangles = set()

    def add(a, b, c):
        face = tuple(sorted((a, b, c)))
        assert len(set(face)) == 3 and face not in triangles
        triangles.add(face)

    def copy(a, b, u, w):
        add(0, a, u)
        add(0, b, w)
        add(a, b, u)
        add(u, b, w)

    for t in reversed(range(3)):
        line, h, rt = slots[t], hubs[t], lengths[t]
        source = (1, 2) if t == 2 else (slots[t + 1][lengths[t + 1]], hubs[t + 1])
        for s in (6 + 4 * t, 8 + 4 * t):
            copy(*source, s, s + 1)
        if t == 0:
            copy(1, 2, line[0], h)
        else:
            add(0, line[0], h)
        for i in range(rt):
            s = 6 + 4 * t + 2 * (i % 2)
            copy(s, s + 1, line[i + 1], line[i])
            add(line[i + 1], line[i], h)

    for t, h in enumerate(hubs):
        for w in slots[(t + 1) % 3][:-1]:
            add(0, h, w)
            for u in slots[t][:-1]:
                add(u, h, w)

    optional = list(product(*(line[:-1] for line in slots)))
    edges = {(0, w) for w in range(1, n)}
    edges.add((1, 2))
    edges.update(e for face in triangles for e in combinations(face, 2))
    assert all(e in edges for face in optional for e in combinations(face, 2))
    return n, slots, edges, triangles, optional


def eliminate(edges, triangles):
    """Exponent of x on every edge, from unordered faces (as in the cube dial)."""
    exponents = {e: 0 for e in edges if 0 in e}
    exponents[1, 2] = 1
    remaining = set(triangles)
    while remaining:
        before = len(remaining)
        for a, b, c in tuple(remaining):
            cycle = {(a, b): 1, (b, c): 1, (a, c): -1}
            missing = cycle.keys() - exponents.keys()
            assert missing
            if len(missing) == 1:
                e = missing.pop()
                exponents[e] = -cycle[e] * sum(
                    s * exponents[f] for f, s in cycle.items() if f != e)
                remaining.remove((a, b, c))
        assert len(remaining) < before
    assert exponents.keys() == edges
    return exponents


def check_fixed(lengths, n, slots, edges, all_faces):
    """Class rows of the cube dial; admitted pairs and triples must be exact."""
    R = max(lengths)
    role = list(range(n))
    axis, index = {}, {}
    for t, line in enumerate(slots):
        for i, w in enumerate(line):
            axis[w], index[w] = t, i
            if 0 < i < lengths[t]:
                role[w] = n + 4 * t + i % 4
    classes = sorted(set(role))
    assert len(classes) <= 36
    rows = [([1] * n, 3)]

    def masks(faces):
        return {frozenset(role[w] for w in f) for f in faces}

    pairs, triples = masks(edges), masks(all_faces)
    for a in classes:
        rows.append(([int(t == a) for t in role], 1))
        rows.append(([3 if t == a else int({a, t} not in pairs) for t in role], 3))
    for pair in pairs:
        rows.append(([2 if t in pair else int(pair | {t} not in triples)
                      for t in role], 4))
    gaps = defaultdict(set)
    for a, b in edges:
        if a in axis and axis.get(b) == axis[a]:
            gaps[role[a], role[b]].add(index[b] - index[a])
    for (a, b), diffs in gaps.items():
        assert diffs == {1} and (b, a) not in gaps
        for sign in (-1, 1):
            row = [0] * n
            for w, i in index.items():
                if role[w] in (a, b):
                    row[w] = R + 1 + (sign if role[w] == b else -sign) * i
            rows.append((row, 2 * (R + 1) + sign))
    assert len(rows) <= 739
    for a, b in combinations(range(n), 2):
        ok = all(w[a] + w[b] <= cap for w, cap in rows)
        assert ok == ((a, b) in edges)
    for a, b, c in combinations(range(n), 3):
        ok = all(w[a] + w[b] + w[c] <= cap for w, cap in rows)
        assert ok == ((a, b, c) in all_faces)
    return len(rows)


def scores(lengths, slots, rhos, strides, n):
    """Forward and reverse rows. rhos[t] permutes line t's active indices."""
    M = lengths[0] * lengths[1] * lengths[2]
    up, down = [0] * n, [0] * n
    for t, line in enumerate(slots):
        for i, w in enumerate(line[:-1]):
            q = rhos[t][i]
            up[w] = M - (lengths[t] - 1 - q) * strides[t]
            down[w] = M - q * strides[t]
    return up, down


def mixed_strides(lengths, significance):
    """Strides for the position digits; significance lists lines, most significant first."""
    strides, s = [0, 0, 0], 1
    for t in reversed(significance):
        strides[t] = s
        s *= lengths[t]
    return strides


def check(lengths, rhos, significance, all_intervals=False, fixed=True):
    """Return the list of orders by position. Asserts every claim of the note."""
    n, slots, edges, faces, optional = panel(lengths)
    if fixed:
        check_fixed(lengths, n, slots, edges, faces | set(optional))
    ex = eliminate(edges, faces)
    M = lengths[0] * lengths[1] * lengths[2]
    strides = mixed_strides(lengths, significance)
    up, down = scores(lengths, slots, rhos, strides, n)
    for w in (up, down):
        assert min(w) == 0 and max(w) == M
        assert all(sum(w[v] for v in f) <= 2 * M for f in edges | faces)
    by_position = [None] * M
    for face in optional:
        order = ex[face[0], face[1]] + ex[face[1], face[2]] - ex[face[0], face[2]]
        u = sum(up[v] for v in face) - 2 * M - 1
        assert 0 <= u < M and by_position[u] is None
        assert sum(down[v] for v in face) == 3 * M - u
        by_position[u] = (face, order)
    assert sorted(o for _, o in by_position) == list(range(1, M + 1))
    orders = [o for _, o in by_position]
    ordered = [f for f, _ in by_position]
    intervals = product(range(M + 1), repeat=2) if all_intervals else (
        (p, p + 1) for p in range(M))
    for start, stop in intervals:
        selected = [f for f in optional
                    if sum(up[v] for v in f) <= 2 * M + stop
                    and sum(down[v] for v in f) <= 3 * M - start]
        assert sorted(selected) == sorted(ordered[start:stop])
        if stop == start + 1:
            assert len(selected) == 1
    return orders


def rev(x, bits):
    return int(format(x, f"0{bits}b")[::-1], 2) if bits else 0


def bit_reversal(L):
    """Block sizes lA+lB+lC=L, value blocks A,B,C; position = reversed bits."""
    lA = -(-L // 3)
    lB = -(-(L - lA) // 2)
    lC = L - lA - lB
    lengths = (2 ** lA, 2 ** lB, 2 ** lC)
    rhos = [[rev(i, l) for i in range(2 ** l)] for l in (lA, lB, lC)]
    # position = rev(vC) * 2^(lA+lB) + rev(vB) * 2^lA + rev(vA)
    return lengths, rhos, (2, 1, 0)


def sign_rank_two(perm):
    """Comparison matrix [perm[a] >= perm[b]] is the sign of a rank-two form."""
    for a in range(len(perm)):
        for b in range(len(perm)):
            lhs = (perm[a] + 0.5) * 1 + 1 * (-perm[b])   # <(p(a)+1/2, 1), (1, -p(b))>
            assert (lhs > 0) == (perm[a] >= perm[b])
    return True


def check_additive(lengths, g):
    """Remark: value digits listed by increasing g_A(i)+g_B(j)+g_C(k) (distinct sums)."""
    n, slots, edges, faces, optional = panel(lengths)
    ex = eliminate(edges, faces)
    G = max(max(gt) for gt in g)
    Mp = 3 * G + 1
    up, down = [0] * n, [0] * n
    for t, line in enumerate(slots):
        for i, w in enumerate(line[:-1]):
            up[w], down[w] = Mp - G + g[t][i], Mp - g[t][i]
    assert all(sum(w[v] for v in f) <= 2 * Mp for w in (up, down) for f in edges | faces)
    key = {f: sum(g[t][idx] for t, idx in enumerate(
        slots[t].index(v) for t, v in enumerate(f))) for f in optional}
    ordered = sorted(optional, key=key.get)
    assert len(set(key.values())) == len(optional)
    for f in optional:
        assert all(sum(w[v] for v in f) > 2 * Mp for w in (up, down))
    orders = []
    for f in ordered:
        sel = [h for h in optional if sum(up[v] for v in h) <= sum(up[v] for v in f)
               and sum(down[v] for v in h) <= sum(down[v] for v in f)]
        assert sel == [f]
        orders.append(ex[f[0], f[1]] + ex[f[1], f[2]] - ex[f[0], f[2]])
    return orders
