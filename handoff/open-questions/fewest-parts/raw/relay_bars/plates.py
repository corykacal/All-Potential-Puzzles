"""Three-bar machines from plates, ward rulers and hubs.  Machines are given by two lists of labelled places per bar
and three yes/no tables of open pairs."""
from itertools import combinations


def jobs(A):
    return [(a, b) for a in range(A) for b in range(a, A)]


class Three:
    """labels[i] = list of place labels of bar i; open_(i,j) tables as sets of index pairs; read(pose)->state/None"""
    def __init__(s, bars, P, Q, R, read):
        s.bars, s.read = bars, read
        u, v, w = bars
        s.P = [[j for j, y in enumerate(v) if P(x, y)] for x in u]
        s.Q = [{k for k, z in enumerate(w) if Q(x, z)} for x in u]
        s.R = [{k for k, z in enumerate(w) if R(y, z)} for y in v]
        s.size = tuple(map(len, bars))

    def poses(s):
        return {(i, j, k) for i, row in enumerate(s.P) for j in row for k in s.Q[i] & s.R[j]}


def two(h, A, M, L, edges, assign=None):
    """Two rulers and a latch. States (a, i) = a*h+i. edges: set of sorted pairs."""
    E = {tuple(sorted(e)) for e in edges}
    tiles = [(t, al, sg) for t in range(L) for al in range(M) for sg in (0, 2)]
    js = jobs(A)
    assert len(tiles) >= len(js)
    use = dict(zip(tiles, js))
    u = [(x, i) for i in range(h) for x in ['g', 'ro', 'r', 'm', 'x', 'J']+list(range(L))]
    v = [('k', i, al, 0) if sd == 0 else ('s', i, al, 1) if sd == 1 else ('k', i, al, 2)
         for i in range(h) for al in range(M) for sd in range(3)]
    v += [(c, a) for a in range(A) for c in 'dce']
    w = []
    for (t, al, sg), (a, b) in use.items():
        w += [('Z',), ('T', a), ('C0', a), ('C', a, sg), ('J', al, sg, a), ('H', al, sg, a), ('D', t, al, sg),
              ('C', b, sg), ('C0', b), ('T', b)]
    w += [('Z',)]

    def P(x, y):
        c, i = x
        if y[0] == 's':
            return True
        if y[0] == 'k':
            _, j, al, sg = y
            if c == 'r':
                return True
            if c == 'J':
                return i == j
            if isinstance(c, int) and (c, al, sg) in use:
                a, b = use[c, al, sg]
                p, q = a*h+j, b*h+i
                return (min(p, q), max(p, q)) in E and (a != b or j < i)
            return False
        return c in {'d': ('r',), 'c': ('ro', 'r'), 'e': ('r', 'm', 'x')}[y[0]]

    def Q(x, z):
        c = x[0]
        return c in {'Z': ('x',), 'T': ('ro', 'r', 'x'), 'C0': ('ro', 'x'), 'J': ('J', 'x')}.get(z[0], ()) or \
            z[0] == 'C' and c != 'g' or z[0] == 'H' or z[0] == 'D' and c in ('x', z[1])

    def R(y, z):
        k = z[0]
        if y[0] == 'e':
            return True
        if k == 'Z':
            return False
        if k == 'T':
            return True
        if k == 'C0':
            return y[0] == 's' or y == ('c', z[1])
        if k == 'C':
            return y[0] == 's' or y == ('c', z[1]) or y[0] == 'k' and y[3] == z[2]
        if k in 'JH':
            return y[0] == 'k' and y[2:] == z[1:3] or k == 'H' and y[0] == 's' and y[2] == z[1]
        return y[0] == 'k' and y[2:] == z[2:]

    def read(p):
        x, y, z = u[p[0]], v[p[1]], w[p[2]]
        k = z[0]
        if y[0] == 'e' and not (k == 'T' and x[0] != 'x'):
            return y[1]*h+x[1]
        if k in ('T', 'C0', 'C'):
            return z[1]*h+x[1]
        if k in 'JH':
            return z[3]*h+y[1]
        return None
    return Three((u, v, w), P, Q, R, read)


def steps(p):
    for i in range(3):
        for e in (-1, 1):
            yield p[:i]+(p[i]+e,)+p[i+1:]


def pieces(cells):
    left, out = set(cells), []
    while left:
        todo = [left.pop()]
        piece = set(todo)
        while todo:
            for q in steps(todo.pop()):
                if q in left:
                    left.remove(q); piece.add(q); todo.append(q)
        out.append(piece)
    return out


def check(m, n, edges):
    L = m.poses()
    at = {p: m.read(p) for p in L}
    st = [set() for _ in range(n)]
    for p, a in at.items():
        if a is not None:
            st[a].add(p)
    for a, s in enumerate(st):
        c = pieces(s)
        assert len(c) == 1, (a, len(c), [[tuple(m.bars[i][p[i]] for i in range(3)) for p in list(x)[:3]] for x in sorted(c, key=len)[:4]])
    found = []
    for c in pieces(p for p in L if at[p] is None):
        d = sorted(at[q] for p in c for q in steps(p) if at.get(q) is not None)
        assert len(d) == 2, (d, c)
        found.append(tuple(d))
    for p in L:
        for q in steps(p):
            assert q not in L or None in (at[p], at[q]) or at[p] == at[q], [(tuple(m.bars[i][x[i]] for i in range(3)), at[x]) for x in (p, q)]
    assert sorted(found) == sorted(map(tuple, map(sorted, edges))), (found, edges)
    return L, st


def collapse(cells):
    """Free-face collapse of the complex of all filled cubes on the given poses. True if one point is left."""
    cells = set(cells)
    cub = {(p, ()) for p in cells}
    lev = cub
    for _ in range(3):
        nx = set()
        for p, ax in lev:
            for i in range(ax[-1]+1 if ax else 0, 3):
                if (p[:i]+(p[i]+1,)+p[i+1:], ax) in lev:
                    nx.add((p, ax+(i,)))
        cub |= nx
        lev = nx

    def faces(c):
        p, ax = c
        for i in ax:
            r = tuple(j for j in ax if j != i)
            yield p, r
            yield p[:i]+(p[i]+1,)+p[i+1:], r

    def co(c):
        p, ax = c
        for i in range(3):
            if i not in ax:
                r = tuple(sorted(ax+(i,)))
                for q in (p, p[:i]+(p[i]-1,)+p[i+1:]):
                    if (q, r) in cub:
                        yield q, r
    todo = list(cub)
    while todo:
        c = todo.pop()
        if c not in cub:
            continue
        up = list(co(c))
        if len(up) == 1:
            t = up[0]
            if not any(True for _ in co(t)):
                cub -= {c, t}
                todo += [f for f in faces(t) if f in cub]
                todo += [g for f in faces(c) if f in cub for g in [f]]
    return len(cub) == 1


if __name__ == '__main__':
    import random, sys
    rng = random.Random(1)
    for h, A, M, Lg in [(1, 2, 1, 2), (2, 1, 1, 1), (2, 2, 1, 2), (1, 3, 1, 3), (2, 2, 2, 1), (3, 2, 1, 2), (2, 3, 2, 2), (3, 3, 1, 3)]:
        n = h*A
        al = list(combinations(range(n), 2))
        todo = [[e for i, e in enumerate(al) if b >> i & 1] for b in range(1 << len(al))] if n <= 4 else \
            [[], al]+[[e for e in al if rng.random() < .5] for _ in range(4)]
        for E in todo:
            m = two(h, A, M, Lg, E)
            L, st = check(m, n, E)
            assert all(collapse(s) for s in st)
        print(h, A, M, Lg, 'n', n, 'size', m.size, 'poses', len(L), 'graphs', len(todo), flush=True)
