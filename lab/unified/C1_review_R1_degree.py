"""Referee R1. Adversarial test of the vanishing step (A5) of the addendum in REVIEW_R1.md, smallest case n=2, k=1.

Claim tested.  M closed surface of genus 2, p : N0 -> M a map of odd degree from a closed surface, s : N0 -> G a simplicial
map to a graph.  Then some component C of a vertex fibre of s has noncyclic image p_* pi_1(C) in pi_1(M).
(If all images were cyclic, p^*[theta] would factor through H^2 of a 1-dimensional complex.)
Edge fibres push into vertex fibres, so vertex fibres suffice.

The image is computed in pi_1(M) itself: tree/cotree reduction gives a one-relator presentation with relator of length 8 in
which pieces have length 1, so Dehn's algorithm solves the word problem.  A subgroup is cyclic iff its generators commute
with the first nontrivial one (centralizers of nontrivial elements are infinite cyclic).

Search.  N0 = subdivision of M with k handles added inside triangles (degree one).  Simulated annealing on s tries to make
every fibre image cyclic.  Control: the same search on a torus, with rank in Z^2 in place of commutation, must succeed.
Cross-check: for p = identity the answer is compared with the Euler characteristic criterion of C1_review_R1_fibres.py.
Run: python3 -I C1_review_R1_degree.py
"""
import itertools
import math
import random

random.seed(5)


def torus7():
    return [tuple(sorted((i + a) % 7 for a in t)) for i in range(7) for t in ((0, 1, 3), (0, 2, 3))]


def relabel(F):
    names = {v: i for i, v in enumerate(sorted({x for t in F for x in t}))}
    return [tuple(sorted(names[x] for x in t)) for t in F]


def connected_sum(F, G):
    n = 1 + max(max(f) for f in F)
    G = [tuple(x + n for x in g) for g in G]
    m = dict(zip(G[0], F[0]))
    return relabel(F[1:] + [tuple(sorted(m.get(x, x) for x in t)) for t in G[1:]])


def edges(F):
    return sorted({e for t in F for e in itertools.combinations(sorted(t), 2)})


def nbrs(F):
    nb = {}
    for a, b in edges(F):
        nb.setdefault(a, set()).add(b)
        nb.setdefault(b, set()).add(a)
    return nb


def inv(w):
    return tuple(-x for x in reversed(w))


def free(w):
    out = []
    for x in w:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


class Group:
    """pi_1 of a closed triangulated surface, by tree/cotree reduction"""
    def __init__(self, F):
        nb = nbrs(F)
        tree, seen, q = set(), {F[0][0]}, [F[0][0]]
        for x in q:
            for y in sorted(nb[x]):
                if y not in seen:
                    seen.add(y)
                    tree.add((min(x, y), max(x, y)))
                    q.append(y)
        by = {}
        for t in F:
            for e in itertools.combinations(t, 2):
                by.setdefault(e, []).append(t)
        parent, order, seen = {}, [F[0]], {F[0]}
        for t in order:
            for e in itertools.combinations(t, 2):
                if e in tree:
                    continue
                for u in by[e]:
                    if u not in seen:
                        seen.add(u)
                        parent[u] = e
                        order.append(u)
        assert len(order) == len(F)
        co = set(parent.values())
        gens = [e for e in edges(F) if e not in tree and e not in co]
        self.lab = {e: () for e in tree}
        self.lab.update({e: (i + 1,) for i, e in enumerate(gens)})
        for t in reversed(order[1:]):
            a, b, c = t
            e = parent[t]
            w = {(a, b): lambda: inv(self.w(b, c) + self.w(c, a)), (b, c): lambda: inv(self.w(c, a) + self.w(a, b)),
                 (a, c): lambda: self.w(a, b) + self.w(b, c)}[e]()
            self.lab[e] = free(w)
        a, b, c = order[0]
        r = list(free(self.w(a, b) + self.w(b, c) + self.w(c, a)))
        while len(r) > 1 and r[0] == -r[-1]:
            r = r[1:-1]
        self.rank, self.rel = len(gens), tuple(r)
        assert len(r) == 2 * len(gens) and sorted(map(abs, r)) == sorted(list(range(1, len(gens) + 1)) * 2)
        self.rule = {}
        L = len(r)
        if L >= 8:
            h = L // 2 + 1
            for s in (self.rel, inv(self.rel)):
                for i in range(L):
                    c = s[i:] + s[:i]
                    assert c[:h] not in self.rule
                    self.rule[c[:h]] = inv(c[h:])
            two = [c for s in (self.rel, inv(self.rel)) for c in zip(s, s[1:] + s[:1])]
            assert len(two) == len(set(two))                  # pieces have length 1, so C'(1/7)
            self.h = h

    def w(self, x, y):
        if x == y:
            return ()
        return self.lab[x, y] if x < y else inv(self.lab[y, x])

    def dehn(self, w):
        out, todo = [], list(reversed(w))
        while todo:
            x = todo.pop()
            if out and out[-1] == -x:
                out.pop()
                continue
            out.append(x)
            k = tuple(out[-self.h:])
            if k in self.rule:
                del out[-self.h:]
                todo += reversed(self.rule[k])
        return tuple(out)

    def cyclic(self, gens):
        """hyperbolic case"""
        g = [x for x in (self.dehn(x) for x in gens) if x]
        return all(not self.dehn(g[0] + x + inv(g[0]) + inv(x)) for x in g[1:])

    def cyclic_torus(self, gens):
        v = [(x.count(1) - x.count(-1), x.count(2) - x.count(-2)) for x in gens]
        return all(a * d == b * c for (a, b), (c, d) in itertools.combinations([x for x in v if x != (0, 0)], 2))


def fibre_components(f, nb):
    left, out = set(f), []
    while left:
        r = left.pop()
        c, par = [r], {r: None}
        for x in c:
            for y in nb[x]:
                if y in left and f[y] == f[r]:
                    left.discard(y)
                    par[y] = x
                    c.append(y)
        out.append((c, par))
    return out


def image_gens(G, p, comp, nb):
    c, par = comp
    W = {}
    for x in c:
        W[x] = () if par[x] is None else free(W[par[x]] + G.w(p[par[x]], p[x]))
    return {free(W[x] + G.w(p[x], p[y]) + inv(W[y])) for x in c for y in nb[x] if y in W and x < y and par[y] != x and par[x] != y}


def subdivide(F):
    """barycentric subdivision with the simplicial approximation of the identity (barycentre -> least vertex)"""
    ids, out = {}, []

    def name(s):
        return ids.setdefault(tuple(sorted(s)), len(ids))
    for t in F:
        for q in itertools.permutations(t):
            out.append(tuple(sorted((name(q[:1]), name(q[:2]), name(q)))))
    return out, {i: min(s) for s, i in ids.items()}


def add_handles(F, p, k):
    F, p = list(F), dict(p)
    used = set()
    for _ in range(k):
        t = random.choice([t for t in F if not used & set(t)])
        used |= set(t)
        F.remove(t)
        n = max(p) + 1
        H = [tuple(x + n for x in g) for g in torus7()]
        m = dict(zip(H[0], t))
        for x in range(n, n + 7):
            if x not in m:
                p[x] = p[random.choice(t)]
        F += [tuple(sorted(m.get(x, x) for x in g)) for g in H[1:]]
    used = sorted({x for t in F for x in t})
    ren = {v: i for i, v in enumerate(used)}
    return [tuple(sorted(ren[x] for x in t)) for t in F], {ren[v]: p[v] for v in used}


GRAPHS = {"path": {i: {j for j in (i - 1, i + 1) if 0 <= j < 7} for i in range(7)},
          "cycle": {i: {(i - 1) % 4, (i + 1) % 4} for i in range(4)},
          "theta": {0: {2, 3, 4}, 1: {2, 3, 4}, 2: {0, 1}, 3: {0, 1}, 4: {0, 1}}}


def anneal(G, F, p, adj, steps, cyclic):
    """minimize the number of vertices lying in fibre components with noncyclic image"""
    nb = nbrs(F)
    tri = {}
    for t in F:
        for x in t:
            tri.setdefault(x, []).append(t)
    f = {v: 0 for v in nb}

    def cost():
        return sum(len(c[0]) for c in fibre_components(f, nb) if not cyclic(image_gens(G, p, c, nb)))

    def ok(v):
        for t in tri[v]:
            im = {f[x] for x in t}
            if len(im) > 2 or len(im) == 2 and max(im) not in adj[min(im)]:
                return False
        return True
    cur = best = cost()
    V = sorted(nb)
    for k in range(steps):
        T = 3.0 * (1 - k / steps) + 0.05
        v = random.choice(V)
        old = f[v]
        f[v] = random.choice(sorted(adj[old]))
        if not ok(v):
            f[v] = old
            continue
        new = cost()
        if new <= cur or random.random() < math.exp((cur - new) / T):
            cur = new
            best = min(best, cur)
            if best == 0:
                break
        else:
            f[v] = old
    return best, len(V)


if __name__ == "__main__":
    g2 = connected_sum(torus7(), torus7())
    G = Group(g2)
    print("genus 2: relator", G.rel)
    # sanity of the word problem: every triangle is trivial, the relator is trivial, generators do not commute in general
    for a, b, c in g2:
        assert G.dehn(G.w(a, b) + G.w(b, c) + G.w(c, a)) == ()
    for _ in range(300):                                     # random consequences of the relator are recognized
        w = ()
        for _ in range(random.randint(1, 4)):
            u = tuple(random.choice((-1, 1)) * random.randint(1, 4) for _ in range(random.randint(0, 6)))
            k = random.randrange(8)
            r = G.rel[k:] + G.rel[:k]
            w += u + random.choice((r, inv(r))) + inv(u)
        assert G.dehn(free(w)) == ()
    assert not G.cyclic([(1,), (2,)]) and G.cyclic([(1, 2), (1, 2, 1, 2), (-2, -1)])

    # cross-check with the Euler characteristic criterion, p = id on the 11-vertex surface and simplicial approx on 76
    F1, p1 = subdivide(g2)
    for F, p in ((g2, {v: v for t in g2 for v in t}), (F1, p1)):
        nb, E = nbrs(F), edges(F)
        V = sorted(nb)

        def euler(c):
            c = set(c)
            return len(c) - sum(a in c and b in c for a, b in E) + sum(all(x in c for x in t) for t in F)
        n = yes = 0
        for _ in range(400):
            q = random.uniform(0.3, 0.8)
            f = {v: int(random.random() < q) for v in V}
            comps = fibre_components(f, nb)
            for c in comps:
                rest = [set(u[0]) for u in fibre_components({v: 0 for v in V if v not in set(c[0])},
                                                           {v: nb[v] - set(c[0]) for v in V})]
                chi = euler(c[0]) + sum(euler(u) == 1 for u in rest)
                a, b = chi < 0, not G.cyclic(image_gens(G, p, c, nb))
                assert a == b
                n, yes = n + 1, yes + a
        print(f"two independent noncyclicity tests agree on {n} subcomplexes ({yes} noncyclic), {len(V)} vertices")

    # the attack
    for k in (0, 2, 4):
        for name, adj in GRAPHS.items():
            res = []
            for _ in range(4):
                F, p = add_handles(F1, p1, k)
                res.append(anneal(G, F, p, adj, 2500, G.cyclic))
            print(f"genus {2 + k} -> genus 2, degree one, target {name:5s}: least number of vertices in noncyclic fibres:",
                  [r[0] for r in res], "of", res[0][1])
            assert min(r[0] for r in res) > 0

    # control: torus
    T1, q1 = subdivide(torus7())
    H = Group(torus7())
    for name, adj in GRAPHS.items():
        res = [anneal(H, T1, q1, adj, 6000, H.cyclic_torus) for _ in range(3)]
        print(f"control torus -> {name:5s}: least number of vertices in noncyclic fibres:", [r[0] for r in res], "of", res[0][1])
