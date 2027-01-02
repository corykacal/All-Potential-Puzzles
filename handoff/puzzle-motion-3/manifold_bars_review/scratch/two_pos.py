# Is there a closed surface component with a vertex of degree >= 5 (so genus >= 2 somewhere) in a box of given sizes?
import sys, time
sys.path.insert(0, '/home/user/swarm/manifold_bars_review/scratch/pysat_lib')
from itertools import product, combinations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def run(sizes, wheels=(), limit=100000, verbose=True, tmax=55):
    N = len(sizes); t0 = time.time()
    cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    cl = []
    R = {(i, j, a, b): new() for i, j in combinations(range(N), 2) for a in range(sizes[i]) for b in range(sizes[j])}
    pts = list(product(*map(range, sizes)))
    L = {p: new() for p in pts}; S = {p: new() for p in pts}
    for p in pts:
        lits = [R[i, j, p[i], p[j]] for i, j in combinations(range(N), 2)]
        for l in lits: cl.append([-L[p], l])
        cl.append([L[p]] + [-l for l in lits])
        cl.append([-S[p], L[p]])
    def sh(p, i, d):
        x = p[i] + d
        if i in wheels: x %= sizes[i]
        elif not 0 <= x < sizes[i]: return None
        return p[:i] + (x,) + p[i+1:]
    steps = [(i, d) for i in range(N) for d in (1, -1)]
    sq = {}
    def square(p, s, t):
        q, r = sh(p, *s), sh(p, *t)
        if q is None or r is None: return None
        u = sh(q, *t)
        k = frozenset((p, q, r, u))
        if k not in sq:
            v = sq[k] = new()
            for c in k: cl.append([-v, L[c]])
            cl.append([v] + [-L[c] for c in k])
        return sq[k]
    D = []
    for p in pts:
        nb = [(s, sh(p, *s)) for s in steps if sh(p, *s) is not None]
        for s, q in nb:
            cl.append([-S[p], -L[q], S[q]])
            near = [square(p, s, t) for t, r in nb if t[0] != s[0]]
            for T in combinations(near, 3): cl.append([-S[p]] + [-a for a in T])
            if len(near) < 2: cl.append([-S[p], -L[q]])
            else:
                for T in combinations(near, len(near) - 1): cl.append([-S[p], -L[q]] + list(T))
        # no cube corner
        for (s, q), (t, r), (u, w) in combinations(nb, 3):
            if len({s[0], t[0], u[0]}) == 3:
                cl.append([-S[p], -square(p, s, t), -square(p, s, u), -square(p, t, u)])
        if len(nb) >= 5:
            d = new(); D.append(d)
            c = CardEnc.atleast(lits=[L[q] for s, q in nb], bound=5, top_id=cnt[0], encoding=EncType.seqcounter)
            cnt[0] = max(cnt[0], c.nv)
            cl.extend([-d] + x for x in c.clauses)
            cl.append([-d, S[p]])
    cl.append(D)
    s = Solver(name='cadical153', bootstrap_with=cl)
    it = 0
    while s.solve():
        it += 1
        m = set(x for x in s.get_model() if x > 0)
        P = {p for p in pts if L[p] in m}; SS = {p for p in pts if S[p] in m}
        # component with a vertex of degree five
        for p0 in SS:
            nb = [st for st in steps if sh(p0, *st) in P]
            if len(nb) < 5: continue
            comp = {p0}; todo = [p0]
            while todo:
                x = todo.pop()
                for st in steps:
                    y = sh(x, *st)
                    if y in P and y not in comp: comp.add(y); todo.append(y)
            good = True
            for x in comp:
                st = [a for a in steps if sh(x, *a) in P]
                adj = {a: [b for b in st if b[0] != a[0] and sh(sh(x, *a), *b) in P] for a in st}
                seen = {st[0]}; todo = [st[0]]
                while todo:
                    for b in adj[todo.pop()]:
                        if b not in seen: seen.add(b); todo.append(b)
                if len(seen) < len(st): good = False; break
            if good:
                chi4 = sum(4 - len([a for a in steps if sh(x, *a) in P]) for x in comp)
                studs = {(i, j): [(a, b) for a in range(sizes[i]) for b in range(sizes[j]) if R[i, j, a, b] not in m] for i, j in combinations(range(N), 2)}
                if verbose: print(sizes, wheels, 'FOUND chi', chi4 / 4, 'poses of piece', len(comp), 'of', len(P), {k: v for k, v in studs.items() if v}, round(time.time() - t0, 1), 's', flush=True)
                return True, comp, studs
            break
        s.add_clause([-x if x in m else x for x in R.values()])
        if it > limit or time.time() - t0 > tmax: print(sizes, 'gave up', it); return None
    if verbose: print(sizes, wheels, 'NONE, complete', 'after', it, 'pinched', round(time.time() - t0, 1), 's', flush=True)
    return False, None, None

if __name__ == '__main__':
    for a in sys.argv[1:]:
        sz, _, wh = a.partition(':')
        run([int(c) for c in sz], tuple(int(c) for c in wh))
