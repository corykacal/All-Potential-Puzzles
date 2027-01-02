#!/usr/bin/env python3
"""R5 referee check 7: the nonconcurrence condition for the worked example of A1.

A1/check.py verifies, for one explicit choice of directions on the 3 by 3 grid of a
commuting square, that actual and rival fraction lists are disjoint, and says that the
remaining generic condition of the four-mover theorem (no three fraction lines of the
three colour pairs concurrent in the interior, i.e. r12 r23 != r13 for all listed ratios)
was not checked.  This script checks it: all products are compared with the r13 list
modulo the prime 2^31-1, and every modular coincidence is then decided exactly.  It also
checks that every three of the directions are independent.

Usage: python3 -B R5_concurrency_check.py
"""
import io
import contextlib
import runpy
from fractions import Fraction as Fr
import numpy as np

with contextlib.redirect_stdout(io.StringIO()):
    ns = runpy.run_path(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'A1_check.py'))
rat = ns['rat']
P = 2**31-1


def residues(pair):
    act, riv = rat[pair]
    L = sorted(act | riv)
    for a, b in L:
        assert b % P and a % P
    return L, np.array([a*pow(b, -1, P) % P for a, b in L], dtype=np.uint64)


L12, r12 = residues((1, 2))
L13, r13 = residues((1, 3))
L23, r23 = residues((2, 3))
table = np.zeros(P//8+1, dtype=np.uint8)
np.bitwise_or.at(table, (r13 >> np.uint64(3)).astype(np.int64), (1 << (r13 & np.uint64(7))).astype(np.uint8))
where = {}
for k, x in enumerate(r13.tolist()):
    where.setdefault(x, []).append(k)
hits = exact = 0
for i, a in enumerate(r12):
    x = a*r23 % np.uint64(P)
    h = (table[(x >> np.uint64(3)).astype(np.int64)] >> (x & np.uint64(7)).astype(np.uint8)) & 1
    for j in np.nonzero(h)[0]:
        hits += 1
        v = Fr(*L12[i])*Fr(*L23[j])
        for k in where[int(x[j])]:
            if v == Fr(*L13[k]):
                exact += 1
from itertools import combinations
det = ns['det']
U = list(ns['U'].values())
n3 = 0
for t in combinations(U, 3):
    assert det(*t) != 0
    n3 += 1
print(f"directions {len(U)}; all {n3} triples of directions independent")
print(f"lines per pair 12:{len(L12)} 13:{len(L13)} 23:{len(L23)}; products tested {len(L12)*len(L23)}; "
      f"modular coincidences {hits} (expected about {len(L12)*len(L23)*len(L13)/P:.0f}); true concurrences {exact}")
