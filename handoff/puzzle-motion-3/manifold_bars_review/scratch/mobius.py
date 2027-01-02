# Search a closed surface piece WITHOUT orientation.  usage: nonor.py sizes:wheels tmax ; a cycle z of edge crossings with odd sign is demanded.
import sys, time
sys.path.insert(0, '/home/user/swarm/manifold_bars_review/scratch/pysat_lib')
from itertools import product, combinations
from pysat.solvers import Solver
def run(sizes, wheels, tmax, seed=0):
    N = len(sizes); t0 = time.time(); cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    cl = []
    R = {(i, j, a, b): new() for i, j in combinations(range(N), 2) for a in range(sizes[i]) for b in range(sizes[j])}
    pts = list(product(*map(range, sizes))); L = {p: new() for p in pts}; S = {p: new() for p in pts}
    for p in pts:
        lits = [R[i, j, p[i], p[j]] for i, j in combinations(range(N), 2)]
        for l in lits: cl.append([-L[p], l])
        cl.append([L[p]] + [-l for l in lits]); cl.append([-S[p], L[p]])
    def sh(p, i, d):
        x = p[i] + d
        if i in wheels: x %= sizes[i]
        elif not 0 <= x < sizes[i]: return None
        return p[:i] + (x,) + p[i+1:]
    steps = [(i, d) for i in range(N) for d in (1, -1)]
    sq = {}; info = {}
    for p in pts:                                   # squares by lowest corner
        for i, j in combinations(range(N), 2):
            q, r = sh(p, i, 1), sh(p, j, 1)
            if q is None or r is None: continue
            u = sh(q, j, 1); v = new(); sq[p, i, j] = v
            for c in (p, q, r, u): cl.append([-v, S[c]])
            cl.append([v] + [-S[c] for c in (p, q, r, u)])
            info[p, i, j] = (((p, i), 1), ((q, j), 1), ((r, i), 0), ((p, j), 0))
    def square(p, s, t):
        if s[0] > t[0]: s, t = t, s
        q = p
        if s[1] < 0: q = sh(q, s[0], -1)
        if t[1] < 0: q = sh(q, t[0], -1)
        return sq[q, s[0], t[0]]
    for p in pts:
        nb = [(s, sh(p, *s)) for s in steps if sh(p, *s) is not None]
        for s, q in nb:
            cl.append([-S[p], -L[q], S[q]])
            near = [square(p, s, t) for t, r in nb if t[0] != s[0]]
            for T in combinations(near, 3): cl.append([-a for a in T])
            cl.append([-S[p], -S[q]] + near)
        for (s, q), (t, r), (u, w) in combinations(nb, 3):
            if len({s[0], t[0], u[0]}) == 3: cl.append([-square(p, s, t), -square(p, s, u), -square(p, t, u)])
    # the cycle z: a set of edges crossed, even in every square
    z = {}
    def ze(e):
        if e not in z: z[e] = new()
        return z[e]
    terms = []
    for k, sides in info.items():
        vs = [ze(e) for e, _ in sides]; b = new(); v = sq[k]      # parity of the four is even when the square is present
        for a in product((0, 1), repeat=4):
            if sum(a) % 2: cl.append([-v] + [(-x if y else x) for x, y in zip(vs, a)])
        for (e, s), x in zip(sides, vs):
            if s:
                t = new(); cl += [[-t, x], [-t, v], [t, -x, -v]]; terms.append(t)
    for (p, i), x in z.items():
        q = sh(p, i, 1); cl += [[-x, S[p]], [-x, S[q]]]; terms.append(x)
        near = [square(p, (i, 1), t) for t in steps if t[0] != i and sh(p, *t) is not None]
        for T in combinations(near, len(near) - 1): cl.append([-x] + list(T))
    import random
    random.Random(seed).shuffle(terms)
    acc = None
    for t in terms:
        if acc is None: acc = t; continue
        n = new(); cl += [[-n, acc, t], [-n, -acc, -t], [n, -acc, t], [n, acc, -t]]; acc = n
    cl.append([acc])
    s = Solver(name='cadical153', bootstrap_with=cl); it = 0
    from mob import analyse
    it = 0
    while time.time() - t0 < tmax:
        it += 1
        if not s.solve(): print(sizes, wheels, 'no one-sided surface with boundary, complete', it, round(time.time() - t0, 1), 's', flush=True); return None
        m = set(x for x in s.get_model() if x > 0); SS = [p for p in pts if S[p] in m]; bad = False
        for p in SS:
            st = [a for a in steps if sh(p, *a) is not None]
            on = [a for a in st if L[sh(p, *a)] in m]
            sqs = {(a, b): square(p, a, b) for a, b in combinations(st, 2) if a[0] != b[0]}
            adj = {a: [] for a in on}
            for (a, b), v in sqs.items():
                if v in m: adj[a].append(b); adj[b].append(a)
            good = bool(on)
            if on:
                seen = {on[0]}; todo = [on[0]]
                while todo:
                    for b in adj[todo.pop()]:
                        if b not in seen: seen.add(b); todo.append(b)
                good = len(seen) == len(on)
            if not good:
                bad = True
                onsq = [k for k, v in sqs.items() if v in m]
                for q in pts:                      # the same pattern is bad everywhere
                    if all(sh(q, *a) is not None for a in on):
                        c = [-S[q]] + [-L[sh(q, *a)] for a in on] + [L[sh(q, *a)] for a in steps if a not in on and sh(q, *a) is not None]
                        c += [(-square(q, a, b) if (a, b) in onsq else square(q, a, b)) for a, b in combinations(on, 2) if a[0] != b[0]]
                        s.add_clause(c)
        if not bad:
            studs = {(i, j): {(a, b) for a in range(sizes[i]) for b in range(sizes[j]) if R[i, j, a, b] not in m} for i, j in combinations(range(N), 2)}
            print(sizes, wheels, 'FOUND', it, round(time.time() - t0, 1), 's', studs, analyse(sizes, studs)[0], flush=True)
            return studs
    print(sizes, 'time is up', it)
if __name__ == '__main__':
    for a in sys.argv[2:]:
        sz, _, wh = a.partition(':'); run([int(c) for c in sz], tuple(int(c) for c in wh), float(sys.argv[1]))
