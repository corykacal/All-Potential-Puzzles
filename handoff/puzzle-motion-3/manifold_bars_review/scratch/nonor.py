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
            for T in combinations(near, len(near) - 1): cl.append([-S[p], -S[q]] + list(T))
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
    acc = None
    for t in terms:
        if acc is None: acc = t; continue
        n = new(); cl += [[-n, acc, t], [-n, -acc, -t], [n, -acc, t], [n, acc, -t]]; acc = n
    cl.append([acc])
    s = Solver(name='cadical153', bootstrap_with=cl); it = 0
    while True:
        ok = s.solve(); it += 1
        if not ok: print(sizes, wheels, 'NONE without orientation, complete', it, round(time.time() - t0, 1), 's', flush=True); return None
        m = set(x for x in s.get_model() if x > 0); P = {p for p in pts if L[p] in m}; left = {p for p in pts if S[p] in m}
        bad = None
        while left:
            p0 = left.pop(); comp = {p0}; todo = [p0]
            while todo:
                x = todo.pop()
                for st in steps:
                    y = sh(x, *st)
                    if y in P and y not in comp: comp.add(y); todo.append(y)
            left -= comp
            good = True
            for x in comp:
                st = [a for a in steps if sh(x, *a) in P]
                if not st: good = False; break
                adj = {a: [b for b in st if b[0] != a[0] and sh(sh(x, *a), *b) in P] for a in st}
                seen = {st[0]}; todo = [st[0]]
                while todo:
                    for b in adj[todo.pop()]:
                        if b not in seen: seen.add(b); todo.append(b)
                if len(seen) < len(st): good = False
            rim = {sh(x, *a) for x in comp for a in steps} - comp - {None}
            if good:
                F = [(x, i, j) for x in comp for i, j in combinations(range(N), 2) if sh(x, i, 1) in P and sh(x, j, 1) in P and sh(sh(x, i, 1), j, 1) in P]
                side = {}
                for x, i, j in F:
                    for e, w in (((x, i), 1), ((sh(x, i, 1), j), 1), ((sh(x, j, 1), i), -1), ((x, j), -1)): side.setdefault(e, []).append(((x, i, j), w))
                nbr = {f: [] for f in F}
                for (f, v), (h, w) in side.values(): nbr[f].append((h, -v * w)); nbr[h].append((f, -v * w))
                col = {F[0]: 1}; todo = [F[0]]; ori = True
                while todo:
                    f = todo.pop()
                    for h, w in nbr[f]:
                        if h not in col: col[h] = col[f] * w; todo.append(h)
                        elif col[h] != col[f] * w: ori = False
                chi = len(comp) - len(side) + len(F)
                if not ori:
                    studs = {(i, j): [(a, b) for a in range(sizes[i]) for b in range(sizes[j]) if R[i, j, a, b] not in m] for i, j in combinations(range(N), 2)}
                    print(sizes, wheels, 'FOUND without orientation, chi', chi, 'poses', len(comp), 'of', len(P), {k: v for k, v in studs.items() if v}, round(time.time() - t0, 1), 's', flush=True); return comp
            else:
                bad = comp
                s.add_clause([-S[p] for p in comp] + [L[q] for q in rim])
        if bad is None: print('inconsistent'); return None
        if time.time() - t0 > tmax: print(sizes, 'time is up', it, flush=True); return None
if __name__ == '__main__':
    for a in sys.argv[2:]:
        sz, _, wh = a.partition(':'); run([int(c) for c in sz], tuple(int(c) for c in wh), float(sys.argv[1]))
