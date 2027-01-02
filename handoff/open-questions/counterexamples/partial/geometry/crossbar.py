"""Crossed sliders and wheels of crossbar_retract.md: continuous legal space against the grid complex K.

axes: list of (kind, m) with kind 'line' (positions [0,m]) or 'circle' (R/mZ).
patterns: list of (qs, iv) with qs a dict axis -> integer station and iv a dict axis -> (l, r), the forbidden interval
around qs[a]. A pattern collides when every participating coordinate lies in its interval. closed=True makes the
intervals closed; this is handled by widening them by eps and making them open, which keeps the homotopy type for
small eps because the forbidden set is a finite union of closed boxes.
"""
import sys
sys.path.insert(0, 'handoff/open-questions/counterexamples/partial/geometry')
from cells import *
from fractions import Fraction as Fr
import itertools as it


def inarc(x, l, r, kind, m):
    if kind == 'line':
        return l < x < r
    L = r - l
    if L >= m:
        return (x - l) % m != 0
    return 0 < (x - l) % m < L


def continuous(axes, patterns, closed=False, eps=Fr(1, 1000)):
    pats = []
    for qs, iv in patterns:
        if closed:
            iv = {a: (l - eps, r + eps) for a, (l, r) in iv.items()}
        pats.append((qs, iv))
    brk = [set(range(m + 1)) if k == 'line' else set(range(m)) for k, m in axes]
    for qs, iv in pats:
        for a, (l, r) in iv.items():
            k, m = axes[a]
            for v in (l, r):
                if k == 'line':
                    if 0 <= v <= m:
                        brk[a].add(Fr(v))
                else:
                    brk[a].add(Fr(v) % m)
    factors = [interval(brk[a]) if axes[a][0] == 'line' else circle(axes[a][1], brk[a]) for a in range(len(axes))]

    def legal(pts):
        for qs, iv in pats:
            if all(inarc(pts[a][0], l, r, axes[a][0], axes[a][1]) for a, (l, r) in iv.items()):
                return False
        return True

    cons = []
    for qs, iv in pats:
        ax = sorted(iv)
        last = ax[-1]

        def coll(*args, iv=iv, ax=ax):
            return False
        cons.append(None)
    # generic pruning: check every pattern once all its axes are fixed
    n = len(factors)
    at = [[] for _ in range(n)]
    for qs, iv in pats:
        at[max(iv)].append(iv)
    out = []
    cur = [None] * n

    def rec(k):
        if k == n:
            out.append(tuple(cur))
            return
        f = factors[k]
        for c in range(len(f)):
            cur[k] = c
            ok = True
            for iv in at[k]:
                if all(inarc(factors[a].point[cur[a]][0], l, r, axes[a][0], axes[a][1]) for a, (l, r) in iv.items()):
                    ok = False
                    break
            if ok:
                rec(k + 1)
        cur[k] = None
    rec(0)
    return factors, out


def grid(axes, patterns):
    factors = [interval(range(m + 1)) if k == 'line' else circle(m, range(m)) for k, m in axes]
    forb = [qs for qs, iv in patterns]
    cells = []
    for combo in it.product(*[range(len(f)) for f in factors]):
        verts = []
        for a, c in enumerate(combo):
            f = factors[a]
            if f.dim[c] == 0:
                verts.append([f.point[c][0]])
            else:
                verts.append([f.point[g][0] for g in f.facets[c]])
        ok = True
        for qs in forb:
            if all(any(v == qs[a] for v in verts[a]) for a in qs):
                ok = False
                break
        if ok:
            cells.append(combo)
    return factors, cells


def compare(axes, patterns, closed=False):
    f, c = continuous(axes, patterns, closed)
    g, k = grid(axes, patterns)
    return betti(f, c), betti(g, k)


def rect(qs, alpha):
    return (dict(qs), {a: (Fr(q) - alpha, Fr(q) + alpha) for a, q in qs.items()})
