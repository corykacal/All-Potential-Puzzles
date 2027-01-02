"""Referee R1. Test of the topological core behind Lemma 3 / Step 4 in the smallest nontrivial case.

Claim tested (n=2, target of dimension k=1).  Let s : M -> T' be a simplicial map from a closed surface of genus >= 2
to a graph.  Then some component C of a fibre has NONCYCLIC image pi_1(C) -> pi_1(M).
(NOTE.md's Lemma 3 gives this only for n >= k+2.  The sharper version n >= k+1 is used in the referee's addendum, so
n=2, k=1 is its extreme case.)

How noncyclic is decided, exactly: C is a component of the full subcomplex on the vertices sent to one vertex of T'.
Let S be a regular neighbourhood of C and S+ = S together with the components of M - S that are discs.
pi_1(C) -> pi_1(M) has image isomorphic to pi_1(S+), and S+ is incompressible (or all of M).  For genus >= 2 the image is
noncyclic iff chi(S+) < 0.  chi(S+) = chi(C) + #{components U of M - C with chi(U) = 1}; M - C retracts to the full
subcomplex on the other vertices.  Preimages of open edges of T' are smaller (they push into both ends), so vertices suffice.

Control: on the 7-vertex torus the same search finds maps to a circle all of whose fibre components have cyclic image,
so the test is able to fail.
Run: python3 -I C1_review_R1_fibres.py
"""
import itertools
import random

random.seed(7)


def torus7(off=0):
    return [tuple(sorted(((i + a) % 7) + off for a in t)) for i in range(7) for t in ((0, 1, 3), (0, 2, 3))]


def connected_sum(F, G):
    """remove one triangle of each and identify the boundaries"""
    n = 1 + max(max(f) for f in F)
    G = [tuple(x + n for x in g) for g in G]
    f, g = F[0], G[0]
    m = dict(zip(g, f))
    out = F[1:] + [tuple(sorted(m.get(x, x) for x in t)) for t in G[1:]]
    names = {v: i for i, v in enumerate(sorted({x for t in out for x in t}))}
    return [tuple(sorted(names[x] for x in t)) for t in out]


def barycentric(F):
    ids, out = {}, []

    def name(s):
        return ids.setdefault(tuple(sorted(s)), len(ids))
    for t in F:
        for p in itertools.permutations(t):
            out.append(tuple(sorted((name(p[:1]), name(p[:2]), name(p)))))
    return out


def edges_of(F):
    return {e for t in F for e in itertools.combinations(sorted(t), 2)}


def check_surface(F):
    E = {}
    for t in F:
        for e in itertools.combinations(sorted(t), 2):
            E[e] = E.get(e, 0) + 1
    assert len(set(F)) == len(F) and all(c == 2 for c in E.values())
    V = {x for t in F for x in t}
    for v in V:                                   # vertex links are single cycles
        link = {}
        for t in F:
            if v in t:
                a, b = [x for x in t if x != v]
                link.setdefault(a, []).append(b)
                link.setdefault(b, []).append(a)
        seen, stack = set(), [next(iter(link))]
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                stack += link[x]
        assert len(seen) == len(link) and all(len(x) == 2 for x in link.values())
    return len(V) - len(E) + len(F)


class Surface:
    def __init__(self, F):
        self.F, self.chi = F, check_surface(F)
        self.V = sorted({x for t in F for x in t})
        self.E = sorted(edges_of(F))
        self.nb = {v: set() for v in self.V}
        for a, b in self.E:
            self.nb[a].add(b)
            self.nb[b].add(a)

    def comps(self, A):
        A, out = set(A), []
        while A:
            st, c = [A.pop()], set()
            while st:
                x = st.pop()
                c.add(x)
                for y in self.nb[x] & A:
                    A.discard(y)
                    st.append(y)
            out.append(c)
        return out

    def euler(self, c):
        return (len(c) - sum(a in c and b in c for a, b in self.E) + sum(all(x in c for x in t) for t in self.F))

    def filled_chi(self, c):
        """chi of S+, as in the header"""
        rest = [u for u in self.comps(set(self.V) - c)]
        return self.euler(c) + sum(self.euler(u) == 1 for u in rest), len(rest)

    def noncyclic(self, c):
        x, k = self.filled_chi(c)
        if self.chi < 0:
            return x < 0
        return k == 0 or x == self.chi and all(self.euler(u) == 1 for u in self.comps(set(self.V) - c))


def random_map(S, adj, steps, start):
    """random simplicial map to a graph T' (adjacency dict).  Glauber moves keeping every triangle inside an edge of T'."""
    f = dict(start)
    tri = {v: [t for t in S.F if v in t] for v in S.V}
    for _ in range(steps):
        v = random.choice(S.V)
        old = f[v]
        f[v] = random.choice(sorted(adj[old] | {old}))
        for t in tri[v]:
            im = {f[x] for x in t}
            if len(im) > 2 or (len(im) == 2 and max(im) not in adj[min(im)]):
                f[v] = old
                break
    return f


def graphs():
    path = {i: {j for j in (i - 1, i + 1) if 0 <= j < 9} for i in range(9)}
    star = {0: {1, 2, 3}}
    for a in (1, 2, 3):
        star[a] = {0, a + 3}
        star[a + 3] = {a}
    cyc = {i: {(i - 1) % 5, (i + 1) % 5} for i in range(5)}
    theta = {0: {2, 3, 4}, 1: {2, 3, 4}, 2: {0, 1}, 3: {0, 1}, 4: {0, 1}}
    return {"path9": path, "tripod": star, "cycle5": cyc, "K_{2,3}": theta}


def distance_map(S, adj, src):
    """start map on the path graph: distance from a random vertex set (folds the surface a lot)"""
    d, q = {x: 0 for x in src}, list(src)
    for x in q:
        for y in sorted(S.nb[x]):
            if y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return {v: min(d[v], len(adj) - 1) for v in S.V}


T = Surface(torus7())
g2 = connected_sum(torus7(), torus7())
g3 = connected_sum(g2, torus7())
surfaces = {"genus2, 11 vertices": Surface(g2), "genus2, subdivided": Surface(barycentric(g2)),
            "genus3, subdivided": Surface(barycentric(g3))}
for name, S in surfaces.items():
    print(name, "chi =", S.chi, "V =", len(S.V))

for name, S in surfaces.items():
    for gname, adj in graphs().items():
        bad = total = 0
        sizes = []
        for run in range(150):
            if gname == "path9":
                start = distance_map(S, adj, random.sample(S.V, random.choice((1, 2, 5))))
            else:
                start = {v: 0 for v in S.V}
            f = random_map(S, adj, 40 * len(S.V), start)
            fib = [c for x in adj for c in S.comps([v for v in S.V if f[v] == x])]
            bad += not any(S.noncyclic(c) for c in fib)
            total += 1
            sizes.append(len({f[v] for v in S.V}))
        print(f"{name:22s} -> {gname:8s} maps={total} mean image size={sum(sizes)/total:.1f} "
              f"maps with all fibre images cyclic: {bad}")
        assert bad == 0

# control: product triangulation of the torus, projected to a circle.  All fibre images are cyclic.
adj = {i: {(i - 1) % 3, (i + 1) % 3} for i in range(3)}
m, k = 9, 9
tri = []
for i in range(m):
    for j in range(k):
        a, b, c, d = (i, j), ((i + 1) % m, j), (i, (j + 1) % k), ((i + 1) % m, (j + 1) % k)
        tri += [(a, b, d), (a, c, d)]
ids = {v: n for n, v in enumerate(sorted({v for t in tri for v in t}))}
P = Surface([tuple(sorted(ids[v] for v in t)) for t in tri])
assert P.chi == 0
f = {ids[(i, j)]: i // 3 for i in range(m) for j in range(k)}
fib = [c for x in adj for c in P.comps([v for v in P.V if f[v] == x])]
print("control: torus -> circle, noncyclic fibre components:", sum(P.noncyclic(c) for c in fib), "of", len(fib))
assert not any(P.noncyclic(c) for c in fib)
print("constant map of the torus is detected as noncyclic:", P.noncyclic(set(P.V)))
