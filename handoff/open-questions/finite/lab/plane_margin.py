"""Precision of r additive rows for p projective planes on one common triangle.

  python -B lab/plane_margin.py rows R P        print explicit rows and their checked margin
  python -B lab/plane_margin.py best P R [SEC]  find the best margin by exact certificates

Labels are 0,1,2 (shared) and 3+3h+i (private label i of plane h). Needs scipy and
python-sat for the second command only.
"""
import sys, time
from fractions import Fraction as Fr
from itertools import combinations, permutations, product


def u(h, i):
    return 3+3*h+i % 3


def supports(p):
    """number of labels, allowed triangles, smallest forbidden sets"""
    faces, non = [frozenset((0, 1, 2))], []
    for h in range(p):
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            faces += [frozenset((i, j, u(h, k))), frozenset((i, u(h, i), u(h, j))),
                      frozenset((i, u(h, i), u(h, k)))]
            non += [frozenset((i, j, u(h, i))), frozenset((i, j, u(h, j))),
                    frozenset((i, u(h, j), u(h, k)))]
        non.append(frozenset(u(h, i) for i in range(3)))
    for a, b in combinations(range(p), 2):
        non += [frozenset((u(a, i), u(b, k))) for i in range(3) for k in range(3)]
    return 3+3*p, faces, non


def margin(p, rows):
    """Exact uniform margin of weight vectors after scaling each to largest weight one."""
    n, faces, non = supports(p)
    low = {x: [] for x in non}
    data = []
    for w in rows:
        assert len(w) == n and min(w) >= 0 and max(w) > 0
        top = max(w)
        data.append(([Fr(x)/top for x in w], max(sum(w[i] for i in f) for f in faces)))
    best = []
    for x in non:
        best.append(max((sum(v[i] for i in x)-Fr(c)/max(w))/2
                        for (v, c), w in zip(data, rows)))
    return min(best)


def exponent(r):
    return 2*r//3-3


def levels(r, m, c):
    """(heavy label, level) of plane c in each of the r-3 free rows, for c < m**exponent(r)"""
    e = exponent(r)
    a, b = (e+1)//2, e//2
    d = [c//m**k % m for k in range(e)]
    x, y = d[:a], d[a:]
    M = b*(m-1)
    first = [(0, t) for t in x]
    second = [(1, t) for t in y]+[(1, sum(x)+M-sum(y))]
    third = [(2, s+t) for s, t in zip(x, y)]+[(2, sum(x)+M-sum(x[:b])-sum(y))]
    out = first+second+third
    return out+[(2, 0)]*(r-3-len(out))


def build(r, p):
    """Explicit integer rows with gap one and weights at most 4*e*m."""
    e, m = exponent(r), 1
    while m**e < p:
        m += 1
    B = 4*e*(m-1)+4
    rows, caps = [], []
    for i in range(3):
        rows.append([2 if k == i else 1 for k in range(3)]+[3*(k == i) for h in range(p) for k in range(3)])
        caps.append(5)
    table = [levels(r, m, c) for c in range(p)]
    for j in range(r-3):
        i = table[0][j][0]
        w = [0]*(3+3*p)
        w[(i+1) % 3] = 1
        for h in range(p):
            d = 2*table[h][j][1]+2
            w[u(h, i)], w[u(h, i+1)], w[u(h, i+2)] = B-d, d-1, d
        rows.append(w)
        caps.append(B)
    return m, rows, caps


def check_all(p, rows, caps):
    """Every set of labels, by brute force. Small p only."""
    n, faces, _ = supports(p)
    good = set()
    for f in faces:
        for k in range(4):
            good |= {sum(1 << i for i in s) for s in combinations(sorted(f), k)}
    for S in range(1 << n):
        L = [i for i in range(n) if S >> i & 1]
        if all(sum(w[i] for i in L) <= c for w, c in zip(rows, caps)) != (S in good):
            return False
    return True
