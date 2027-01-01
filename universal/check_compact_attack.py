"""Second round of checks: stored gate bits, and three copies with squares. Writes nothing."""
import itertools as it, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "check_compact_compiler.py")).read()
ns = {"__name__": "base"}
exec(compile(src.replace("\nmain()\n", "\n"), "base", "exec"), ns)
faces, inside, betti, cubical_betti = ns["faces"], ns["inside"], ns["betti"], ns["cubical_betti"]
check_reading, subsets = ns["check_reading"], ns["subsets"]


def gate_machine(f):
    """n=2, two copies, each with stored gate bits for C(y), C(z); 24 bits in total."""
    n, N, C, cp = 2, 2, [], []
    for _ in range(2):
        a = N; w = [[N + 1 + 2 * k + i for i in range(2)] for k in range(4)]; g = (N + 9, N + 10)
        cp.append((a, w, g)); N += 11
    C.append([(a, 1) for a, _, _ in cp])
    for a, (y, y2, z, z2), g in cp:
        na = (a, 0)
        for i in range(2):
            for p, q in ((y, y2), (z, z2)):
                C += [[na, (p[i], 0), (q[i], 1)], [na, (p[i], 1), (q[i], 0)]]
            C += [[na, (y[i], 0), (z[i], 1)], [na, (y[i], 0), (i, 1)], [na, (i, 0), (z[i], 1)]]
        for w, h in ((y, g[0]), (z, g[1])):
            for p, q in it.product((0, 1), repeat=2):
                C.append([na, (w[0], 1 - p), (w[1], 1 - q), (h, f[p, q])])
            C.append([na, (h, 1)])
        C.append([na, (y[0], 1), (z[0], 0), (y[1], 1), (z[1], 0)])   # not both coordinates free
    (a, (y, _, z, _), _), (b, (Y, _, Z, _), _) = cp
    for i in range(2):
        C += [[(a, 0), (b, 0), (Y[i], 0), (y[i], 1)], [(a, 0), (b, 0), (z[i], 0), (Z[i], 1)]]
    return C, N


def copies_betti(R, n, m):
    """Cells of the machine after contracting each inactive copy to one state (proof steps 1, 2)."""
    Fs = faces(R, n); cells = []
    def grow(i, c, last):
        if i == m:
            act = [s for s in c if s]
            if any(s[0] == 1 for s in act):
                cells.extend((tuple(c), x) for x in Fs if inside(x, act[0][1]))
            return
        grow(i + 1, c + [None], last)
        for F in Fs:
            if last is None or inside(last, F):
                for t in (1, 2):
                    grow(i + 1, c + [(t, F)], F)
    grow(0, [], None)
    dim = lambda c: sum(1 for s in c[0] if s and s[0] == 2) + c[1].count(2)
    def bd(c):
        cp, x = c; out = []
        for i, s in enumerate(cp):
            if s and s[0] == 2:
                out += [(cp[:i] + (None,) + cp[i + 1:], x), (cp[:i] + ((1, s[1]),) + cp[i + 1:], x)]
        out += [(cp, x[:i] + (b,) + x[i + 1:]) for i in range(n) if x[i] == 2 for b in (0, 1)]
        return out
    D = max(map(dim, cells))
    return betti([[c for c in cells if dim(c) == d] for d in range(D + 1)], bd), len(cells)


k = 0
for R in subsets(2):
    f = {v: int(v in R) for v in it.product((0, 1), repeat=2)}
    C, N = gate_machine(f)
    assert all(check_reading(C, N, R, 2)), R
    k += 1
print(f"gate bits stored: {k} legal sets at n=2, {N} bits, fit, fibres and components pass")
for R in subsets(2):
    assert copies_betti(R, 2, 3)[0] == cubical_betti(R, 2), R
print("three copies, n=2: all 15 legal sets, Betti numbers match")
sq = set(it.product((0, 1), repeat=2))
print("control, full square with two copies:", copies_betti(sq, 2, 2)[0])
assert copies_betti(sq, 2, 2)[0] != [1]
ring = {v for v in it.product((0, 1), repeat=3) if 0 < sum(v) < 3}
b, c = copies_betti(ring, 3, 2)
print("six-position ring, two copies:", b, cubical_betti(ring, 3), c, "cells"); assert b == cubical_betti(ring, 3)
print("ALL ATTACKS SURVIVED")
