# all closed surface pieces of genus >= 2 (also as a piece of a larger space) in a box of given sizes
import sys, time, collections
sys.path.insert(0, '/home/user/swarm/manifold_bars_review/scratch/pysat_lib')
from itertools import product, combinations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
sz, _, wh = sys.argv[1].partition(':'); sizes = [int(c) for c in sz]; wheels = tuple(int(c) for c in wh); tmax = float(sys.argv[2])
N = len(sizes); t0 = time.time(); cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
cl = []
R = {(i, j, a, b): new() for i, j in combinations(range(N), 2) for a in range(sizes[i]) for b in range(sizes[j])}
pts = list(product(*map(range, sizes)))
L = {p: new() for p in pts}; S = {p: new() for p in pts}
for p in pts:
    lits = [R[i, j, p[i], p[j]] for i, j in combinations(range(N), 2)]
    for l in lits: cl.append([-L[p], l])
    cl.append([L[p]] + [-l for l in lits]); cl.append([-S[p], L[p]])
def sh(p, i, d):
    x = p[i] + d
    if i in wheels: x %= sizes[i]
    return p[:i] + (x,) + p[i+1:] if 0 <= x < sizes[i] else None
steps = [(i, d) for i in range(N) for d in (1, -1)]
sq = {}
def square(p, s, t):
    q, r = sh(p, *s), sh(p, *t); k = frozenset((p, q, r, sh(q, *t)))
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
        for T in combinations(near, len(near) - 1): cl.append([-S[p], -L[q]] + list(T))
    for (s, q), (t, r), (u, w) in combinations(nb, 3):
        if len({s[0], t[0], u[0]}) == 3: cl.append([-S[p], -square(p, s, t), -square(p, s, u), -square(p, t, u)])
    if len(nb) >= 5:
        d = new(); D.append(d)
        c = CardEnc.atleast(lits=[L[q] for s, q in nb], bound=5, top_id=cnt[0], encoding=EncType.seqcounter)
        cnt[0] = max(cnt[0], c.nv); cl.extend([-d] + x for x in c.clauses); cl.append([-d, S[p]])
cl.append(D)
s = Solver(name='cadical153', bootstrap_with=cl)
stat = collections.Counter(); least = {}; it = 0; done = False
while time.time() - t0 < tmax:
    if not s.solve(): done = True; break
    it += 1
    m = set(x for x in s.get_model() if x > 0); P = {p for p in pts if L[p] in m}; left = {p for p in pts if S[p] in m}
    while left:
        p0 = left.pop(); comp = {p0}; todo = [p0]
        while todo:
            x = todo.pop()
            for st in steps:
                y = sh(x, *st)
                if y in P and y not in comp: comp.add(y); todo.append(y)
        left -= comp
        if all(sum(sh(x, *a) in P for a in steps) < 5 for x in comp): continue
        good = True
        for x in comp:
            st = [a for a in steps if sh(x, *a) in P]
            adj = {a: [b for b in st if b[0] != a[0] and sh(sh(x, *a), *b) in P] for a in st}
            seen = {st[0]}; todo = [st[0]]
            while todo:
                for b in adj[todo.pop()]:
                    if b not in seen: seen.add(b); todo.append(b)
            if len(seen) < len(st): good = False
        chi = sum(4 - sum(sh(x, *a) in P for a in steps) for x in comp) / 4
        if good:
            F = [(x, i, j) for x in comp for i, j in combinations(range(N), 2)
                 if sh(x, i, 1) in P and sh(x, j, 1) in P and sh(sh(x, i, 1), j, 1) in P]
            side = {}
            for x, i, j in F:
                for e, w in (((x, i), 1), ((sh(x, i, 1), j), 1), ((sh(x, j, 1), i), -1), ((x, j), -1)):
                    side.setdefault(e, []).append(((x, i, j), w))
            nb = {f: [] for f in F}
            for (f, v), (h, w) in side.values(): nb[f].append((h, -v * w)); nb[h].append((f, -v * w))
            col = {F[0]: 1}; todo = [F[0]]; ori = True
            while todo:
                f = todo.pop()
                for h, w in nb[f]:
                    if h not in col: col[h] = col[f] * w; todo.append(h)
                    elif col[h] != col[f] * w: ori = False
            assert len(col) == len(F)
        key = (chi, 'orientable' if ori else 'NOT orientable') if good else 'pinched'
        stat[key] += 1
        if key not in least or len(comp) < least[key]:
            least[key] = len(comp)
            if key[1] == 'NOT orientable':
                print(sizes, wheels, 'NOT ORIENTABLE chi', chi, 'poses', len(comp), 'of', len(P), {(i, j): [(a, b) for a in range(sizes[i]) for b in range(sizes[j]) if R[i, j, a, b] not in m] for i, j in combinations(range(N), 2)}, round(time.time() - t0, 1), 's', flush=True)
        rim = {sh(x, *a) for x in comp for a in steps} - comp - {None}
        s.add_clause([-S[p] for p in comp] + [L[q] for q in rim])
print(sizes, wheels, 'complete' if done else 'NOT complete', it, 'chi: number of pieces', dict(stat), 'least poses', least, round(time.time() - t0, 1), 's')
