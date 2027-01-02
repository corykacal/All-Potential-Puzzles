"""Generic regular cell complexes given by facet lists: elementary collapses and exact Betti
numbers over GF(2) and Q.  Used for the reduced machine (inactive copies' data forgotten).
Writes nothing."""
from R10_r10_lib import rank_gf2, rank_q


def collapse_generic(cells, facets):
    """cells: iterable of hashable cells; facets(c) -> list of (facet, sign).
    Greedy elementary collapses; returns set of surviving cells."""
    alive = set(cells)
    cof = {c: [] for c in alive}
    for c in alive:
        for f, _ in facets(c):
            if f not in cof:
                raise ValueError("facet not in complex: %r of %r" % (f, c))
            cof[f].append(c)
    coc = {c: len(cof[c]) for c in alive}
    stack = [c for c in alive if coc[c] == 1]

    def drop(c):
        alive.discard(c)
        for f, _ in facets(c):
            if f in alive:
                coc[f] -= 1
                if coc[f] == 1:
                    stack.append(f)
                elif coc[f] == 0:
                    for g, _ in facets(f):
                        if g in alive and coc[g] == 1:
                            stack.append(g)
    while stack:
        s = stack.pop()
        if s not in alive or coc[s] != 1:
            continue
        ts = [t for t in cof[s] if t in alive]
        if len(ts) != 1:
            continue
        t = ts[0]
        if coc[t] != 0:
            continue
        alive.discard(s)
        drop(t)
        # s removed: its facets lose a coface
        for f, _ in facets(s):
            if f in alive:
                coc[f] -= 1
                if coc[f] == 1:
                    stack.append(f)
                elif coc[f] == 0:
                    for g, _ in facets(f):
                        if g in alive and coc[g] == 1:
                            stack.append(g)
    return alive


def betti_generic(cells, facets, dimf, do_collapse=True, exact_limit=30000):
    cells = list(cells)
    if do_collapse:
        cells = list(collapse_generic(cells, facets))
    if not cells:
        return [], [], 0
    D = max(dimf(c) for c in cells)
    lev = [[c for c in cells if dimf(c) == d] for d in range(D + 1)]
    idx = [{c: i for i, c in enumerate(l)} for l in lev]
    r2 = [0] * (D + 2)
    rq = [0] * (D + 2)
    for d in range(1, D + 1):
        rows2, rowsq = [], []
        for c in lev[d]:
            m2, mq = 0, {}
            for f, s in facets(c):
                i = idx[d - 1][f]
                m2 ^= 1 << i
                mq[i] = mq.get(i, 0) + s
            rows2.append(m2)
            rowsq.append(mq)
        r2[d] = rank_gf2(rows2)
        rq[d] = rank_q(rowsq) if len(rowsq) <= exact_limit else None
    b2 = [len(lev[d]) - r2[d] - r2[d + 1] for d in range(D + 1)]
    bq = [None if rq[d] is None or rq[d + 1] is None else len(lev[d]) - rq[d] - rq[d + 1]
          for d in range(D + 1)]
    trim = lambda b: b[:max([i + 1 for i, v in enumerate(b) if v != 0] or [1])]
    return trim(b2), trim(bq), len(cells)


def check_boundary_squared(cells, facets):
    """d o d = 0 over Z on every cell (sanity of signs)."""
    for c in cells:
        acc = {}
        for f, s in facets(c):
            for g, t in facets(f):
                acc[g] = acc.get(g, 0) + s * t
        if any(acc.values()):
            return False
    return True
