"""Whole configuration space of the clause plates of triangle_selector.md, by exact cells, against the cubical complex.

Model, derived from the text: bar i has q_i in [0,24]. A plate with d conditions has barycentric coordinates
lambda_1..lambda_d on the point (d=1), the segment [0,8] (d=2) or the triangle (0,0),(8,0),(0,8) (d=3).
Condition k on bar i with sign s has height h = q_i (s=+1) or 24-q_i (s=-1). It collides when
lambda_k > b_k and h < c_k (nominal b_k = 1/4, c_k = 14). Touching is legal.
"""
import sys
sys.path.insert(0, 'handoff/open-questions/counterexamples/partial/geometry')
from cells import *
from fractions import Fraction as Fr
import itertools as it


def lam(d, p):
    if d == 1:
        return (Fr(1),)
    if d == 2:
        x = p[0]
        return (1 - x / 8, x / 8)
    x, y = p
    return (1 - (x + y) / 8, x / 8, y / 8)


def plate_factor(d, b):
    if d == 1:
        return point_factor((0,))
    if d == 2:
        return interval([0, 8, 8 * (1 - b[0]), 8 * b[1]])
    return polygon([(0, 0), (8, 0), (0, 8)], [(1, 1, 8 * (1 - b[0])), (1, 0, 8 * b[1]), (0, 1, 8 * b[2])])


def continuous(n, plates, b=None, c=None, bar_range=24, reduced=False):
    """plates: list of lists of (bar, sign). b, c: per plate lists of cutoffs (default 1/4 and 14)."""
    if b is None:
        b = [[Fr(1, 4)] * len(p) for p in plates]
    if c is None:
        c = [[Fr(14)] * len(p) for p in plates]
    brk = [{Fr(0), Fr(bar_range)} for _ in range(n)]
    for p, cp in zip(plates, c):
        for (i, s), ck in zip(p, cp):
            brk[i].add(ck if s > 0 else bar_range - ck)
    if reduced:
        # clamp retraction onto [lowest, highest] inner threshold; a bar with no threshold becomes a point
        def red(v):
            inner = sorted(x for x in v if 0 < x < bar_range)
            return interval(inner) if inner else point_factor((bar_range / 2,))
        factors = [red(brk[i]) for i in range(n)]
    else:
        factors = [interval(sorted(v for v in brk[i] if 0 <= v <= bar_range)) for i in range(n)]
    factors += [plate_factor(len(p), bp) for p, bp in zip(plates, b)]
    cons = []
    for pi, (p, bp, cp) in enumerate(zip(plates, b, c)):
        d = len(p)
        for k, ((i, s), bk, ck) in enumerate(zip(p, bp, cp)):
            def coll(qpt, ppt, k=k, d=d, s=s, bk=bk, ck=ck):
                h = qpt[0] if s > 0 else bar_range - qpt[0]
                return lam(d, ppt)[k] > bk and h < ck
            cons.append((i, n + pi, coll))
    cells = legal_cells_dfs(factors, cons)
    return factors, cells


def clause_ok(clause, word):
    return any((word[i] == 1) == (s > 0) for i, s in clause)


def cubical(n, plates):
    factors = [interval([0, 1]) for _ in range(n)]
    cells = []
    for combo in it.product(range(3), repeat=n):
        vals = [(factors[0].point[c][0],) if factors[0].dim[c] == 0 else (0, 1) for c in combo]
        if all(all(clause_ok(p, w) for p in plates) for w in it.product(*vals)):
            cells.append(combo)
    return factors, cells


def compare(n, plates, **kw):
    f, cl = continuous(n, plates, **kw)
    g, ck = cubical(n, plates)
    return betti(f, cl), betti(g, ck), len(cl)
