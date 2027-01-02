"""Referee R1. Combinatorial test of Step 4 (the complex X(s)).

For random simplicial maps s : M -> T' (M = closed genus-2 surface, 76 vertices; T' = 2-sphere boundary of a tetrahedron, or
a full triangle) the cells of X(s)/Gamma are the components of the fibres over barycentres of simplices of T'.
A component over delta is a set of simplices of M mapping ONTO delta, connected through common faces that also map onto delta.
Checks
 1. each component over delta retracts into exactly one component over every face delta' < delta, and the assignment is
    functorial (delta'' < delta' < delta), so X(s)/Gamma is a well defined complex of dimension <= dim T';
 2. Euler characteristic bookkeeping: chi(M) = sum over cells of (-1)^dim(delta) * chi(fibre component);
Run: python3 -I C1_review_R1_complex.py
"""
import itertools
import random

random.seed(11)


def torus7():
    return [tuple(sorted((i + a) % 7 for a in t)) for i in range(7) for t in ((0, 1, 3), (0, 2, 3))]


def connected_sum(F, G):
    n = 1 + max(max(f) for f in F)
    G = [tuple(x + n for x in g) for g in G]
    m = dict(zip(G[0], F[0]))
    out = F[1:] + [tuple(sorted(m.get(x, x) for x in t)) for t in G[1:]]
    names = {v: i for i, v in enumerate(sorted({x for t in out for x in t}))}
    return [tuple(sorted(names[x] for x in t)) for t in out]


def barycentric(F):
    ids, out = {}, []
    name = lambda s: ids.setdefault(tuple(sorted(s)), len(ids))
    for t in F:
        for p in itertools.permutations(t):
            out.append(tuple(sorted((name(p[:1]), name(p[:2]), name(p)))))
    return out


F = barycentric(connected_sum(torus7(), torus7()))
S = {frozenset(c) for t in F for k in (1, 2, 3) for c in itertools.combinations(t, k)}
V = sorted({x for t in F for x in t})
star = {v: [t for t in F if v in t] for v in V}
chiM = sum((-1) ** (len(s) - 1) for s in S)
assert chiM == -2


def components(simps):
    """components of a family closed under 'faces still in the family'"""
    simps = set(simps)
    par = {s: s for s in simps}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for s in simps:
        for x in s:
            t = s - {x}
            if t in simps:
                par[find(s)] = find(t)
    out = {}
    for s in simps:
        out.setdefault(find(s), set()).add(s)
    return list(out.values())


def run(labels, allowed, steps):
    f = {v: 0 for v in V}
    for _ in range(steps):
        v = random.choice(V)
        old = f[v]
        f[v] = random.choice(labels)
        if any(frozenset(f[x] for x in t) not in allowed for t in star[v]):
            f[v] = old
    fam = {}
    for s in S:
        fam.setdefault(frozenset(f[x] for x in s), set()).add(s)
    comp = {d: components(c) for d, c in fam.items()}
    where = {d: {s: i for i, c in enumerate(cs) for s in c} for d, cs in comp.items()}
    # 2. Euler characteristic: a simplex of M over delta is an open cell of dimension dim(s)-dim(delta) in the fibre
    tot = sum((-1) ** (len(d) - 1) * sum((-1) ** (len(s) - len(d)) for s in c) for d, cs in comp.items() for c in cs)
    assert tot == chiM
    face = {}
    for d, cs in comp.items():
        for k in range(1, len(d)):
            for e in itertools.combinations(sorted(d), k):
                e = frozenset(e)
                for i, c in enumerate(cs):                       # 1. retraction: drop the vertices over d - e
                    im = {where[e][frozenset(x for x in s if f[x] in e)] for s in c}
                    assert len(im) == 1
                    face[d, i, e] = im.pop()
    for (d, i, e), j in face.items():
        for k in range(1, len(e)):
            for g in itertools.combinations(sorted(e), k):
                g = frozenset(g)
                assert face[d, i, g] == face[e, j, g]
    return f, comp, face


full3 = {frozenset(c) for k in (1, 2, 3) for c in itertools.combinations(range(3), k)}
bd4 = {frozenset(c) for k in (1, 2, 3) for c in itertools.combinations(range(4), k)}
for name, labels, allowed in (("triangle", range(3), full3), ("sphere", range(4), bd4)):
    cells = [0, 0, 0]
    for _ in range(120):
        f, comp, face = run(list(labels), allowed, random.choice((100, 400, 3000)))
        for d, cs in comp.items():
            cells[len(d) - 1] += len(cs)
    print(f"1-2 ok: 120 maps to the {name}; cells of X(s)/Gamma by dimension: {cells}")
