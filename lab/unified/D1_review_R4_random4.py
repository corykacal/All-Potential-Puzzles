"""Referee R4. Unselected four-dimensional tests: cones on three-complexes obtained by gluing faces of one or two
tetrahedra in every / in random ways (second barycentric subdivision). Criterion (*) against bridge_atlas condition 4,
and against D2 Theorem 1(b) at the cone point with T empty and T = all singular tips."""
import sys, time
from collections import Counter
from D1_review_R4_compare import *
SUB = [fs(c) for k in range(1, 5) for c in combinations(range(4), k)]
CH = []
def grow(c):
    CH.append(tuple(c))
    for s in SUB:
        if c[-1] < s: grow(c+[s])
for s in SUB: grow([s])
def glued(n, gl):
    """n tetrahedra; gl = list of ((t,face),(t',face'),vertex bijection dict). Returns the second subdivision."""
    par = {(t, c): (t, c) for t in range(n) for c in CH}
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for (t, F), (u, G), m in gl:
        for c in CH:
            if c[-1] <= F: par[find((t, c))] = find((u, tuple(fs(m[v] for v in s) for s in c)))
    out = set()
    for t in range(n):
        for c in CH:
            if len(c) != 4: continue
            for p in permutations(range(4)):
                out.add(fs(find((t, tuple(c[i] for i in sorted(p[:k+1])))) for k in range(4)))
    return ints(list(out), key=repr)[0]
def face(i): return fs(range(4)) - {i}
def maps(F, G):
    for p in permutations(sorted(G)): yield dict(zip(sorted(F), p))
def one():
    yield []
    for a, b in combinations(range(4), 2):
        for m in maps(face(a), face(b)): yield [((0, face(a)), (0, face(b)), m)]
    for (a, b), (c, d) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for m in maps(face(a), face(b)):
            for k in maps(face(c), face(d)): yield [((0, face(a)), (0, face(b)), m), ((0, face(c)), (0, face(d)), k)]
def two(rng):
    fl = [(t, face(i)) for t in range(2) for i in range(4)]; rng.shuffle(fl); g = []
    while len(fl) > 1:
        a, b = fl.pop(), fl.pop()
        if rng.random() < .12: continue
        g.append((a, b, dict(zip(sorted(a[1]), rng.sample(sorted(b[1]), 3)))))
    return g
t0 = time.time(); rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1); tally = Counter(); n = 0
src = one() if sys.argv[1] == "one" else (two(rng) for _ in range(10**9))
budget = float(sys.argv[3]) if len(sys.argv) > 3 else 400
for g in src:
    if time.time()-t0 > budget: print("time budget reached"); break
    L = glued(1 if sys.argv[1] == "one" else 2, g)
    if not connected(L): continue
    K = cone(L); a = star(K); b = bridge4(K); n += 1
    links = Counter(surface_type(link(L, fs([v]))) for v in {v for f in L for v in f})
    key = (a[0], b[0], "tips" if links["projective"] else "no tips", a[1].split(": ")[-1] if a[0] is not True else "pass")
    tally[key] += 1
    assert a[0] is b[0] or None in (a[0], b[0]), (g, a, b)
print(n, "glued links tested", f"[{time.time()-t0:.0f}s]")
for k, v in sorted(tally.items(), key=lambda kv: -kv[1]): print(f"  {v:4d}  (*)={k[0]}  repo={k[1]}  {k[2]:8s} {k[3]}")
