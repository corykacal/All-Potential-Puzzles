"""Check the one-latch prize box on rules only: every accessible family on up to three prizes.

A state holds the lists A, A', B, B', latch, button, the open guards, the plugs and the prizes that
are gone. One plate changes at a time. The program compares the out-sets with the family, with the
latch, and with its unions, without the latch.
"""
import itertools, sys

def legal(s, F):
    A, A2, B, B2, l, b, O, T, G = s
    if A not in F or B not in F or A & ~B or bin(B ^ A).count("1") > 1: return False
    if not l and A != A2: return False
    if l and B != B2: return False
    if b and A != B: return False
    D = B if l else A
    return not (O & ~D or T & ~O or T & ~G or (A != B and A & ~T))

def outsets(F, c, latch):
    start = (0,) * 9
    seen, todo = {start}, [start]
    while todo:
        s = todo.pop()
        A, A2, B, B2, l, b, O, T, G = s
        nxt = []
        for p in range(c):
            for k in (0, 1, 2, 3, 6, 7):
                t = list(s); t[k] ^= 1 << p; nxt.append(tuple(t))
            if O >> p & 1 and not T >> p & 1 and not G >> p & 1:
                nxt.append(s[:8] + (G | 1 << p,))
        if not (latch and l and not b): nxt.append(s[:4] + (1 - l,) + s[5:])
        nxt.append(s[:5] + (1 - b,) + s[6:])
        for t in nxt:
            if t not in seen and legal(t, F): seen.add(t); todo.append(t)
    return {s[8] for s in seen}

def unions(F):
    U = set(F)
    while True:
        V = {a | b for a in U for b in U}
        if V == U: return U
        U = V

def accessible(F, c):
    return 0 in F and all(S == 0 or any(S >> p & 1 and S ^ 1 << p in F for p in range(c)) for S in F)

for c in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 4):
    sets = range(1, 2 ** c)
    fams = [frozenset((0,) + q) for k in range(2 ** c) for q in itertools.combinations(sets, k)]
    fams = [F for F in fams if accessible(F, c)]
    for F in fams:
        assert outsets(F, c, True) == F, (F, outsets(F, c, True))
        assert outsets(F, c, False) == unions(F), F
    print(c, "prizes:", len(fams), "families checked,", sum(unions(F) == F for F in fams), "need no latch")
    for n in [c]:
        allf = [frozenset((0,) + q) for k in range(2 ** n) for q in itertools.combinations(sets, k)]
        print("   closed under union:", sum(unions(F) == F for F in allf), "of", len(allf))
