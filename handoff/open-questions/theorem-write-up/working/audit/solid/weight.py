"""What happens to latchBox (N = 3, no helpers) if every rod also falls when it can.
Model: one push (any set of plates in one direction along y, or any rods by one place), then every rod falls
as far as it can along the given axis and direction. The latch rule and the resting switches are taken for granted.
Rods do not touch each other, so the rod places reachable along one plate history are a product of sets."""
from itertools import combinations
N = 3
PL = [('l',u) for u in range(N)] + [('r',u) for u in range(N)] + ['latch','button']
def rules(sw):
    R = []
    for u in range(N):
        for v in range(N):
            if u != v: R.append([(('l',u),0), (('r',v),0), (('sw',u,v),1)])
    for u, v in combinations(range(N), 2):
        R.append([(('l',u),0), (('l',v),0), ('latch',1)])
        R.append([(('r',u),0), (('r',v),0), ('latch',0)])
    for v in range(N): R.append([('button',0), (('r',v),0), (('l',v),1)])
    for c in 'lr': R.append([((c,0),1), ((c,1),1), ((c,2),1)])
    return R
PLACES = [(p,q) for p in (0,1) for q in (0,1)]
def use(w): return 2 if w[1] else w[0]
def run(moves, fall, start_places):
    sw = {(u,v): int((u,v) in moves) for u in range(N) for v in range(N) if u != v}
    R = rules(sw)
    def val(s, x): return sw[x[1:]] if isinstance(x, tuple) and x[0] == 'sw' else s[PL.index(x)]
    def ok(s, c, w): x, b = c[use(w)]; return val(s, x) == b
    def drop(s, c, w):
        if fall is None: return w
        ax, to = fall
        t = (to, w[1]) if ax == 'x' else (w[0], to)
        return t if t != w and ok(s, c, t) else w
    def close(s, c, A):
        A = {drop(s, c, w) for w in A}; todo = list(A)
        while todo:
            w = todo.pop()
            for t in ((1-w[0], w[1]), (w[0], 1-w[1])):
                if ok(s, c, t):
                    t = drop(s, c, t)
                    if t not in A: A.add(t); todo.append(t)
        return frozenset(A)
    def seen(s):
        row = s[3:6] if s[6] else s[0:3]
        return row.index(1)
    def calm(u): return tuple(int(i == u) for i in range(3))*2 + (0, 0)
    out = {}
    for u in range(N):
        s0 = calm(u)
        st = []
        for c in R:
            rest = [w for w in PLACES if ok(s0, c, w) and drop(s0, c, w) == w]
            st.append(close(s0, c, rest if start_places == 'best' else [start_places(rest)]))
        first = (s0, tuple(st)); got = {first}; todo = [first]; reach = set()
        while todo:
            s, sets = todo.pop(); reach.add(seen(s))
            for d in (0, 1):
                free = [i for i in range(8) if s[i] == 1-d]
                for m in range(1, len(free)+1):
                    for S in combinations(free, m):
                        t = tuple(d if i in S else s[i] for i in range(8))
                        if s[6] and not t[6] and not s[7]: continue
                        new = []
                        for c, A in zip(R, sets):
                            B = [w for w in A if ok(t, c, w)]
                            if not B: break
                            new.append(close(t, c, B))
                        else:
                            k = (t, tuple(new))
                            if k not in got: got.add(k); todo.append(k)
        out[u] = sorted(reach)
    return out
cyc = {(0,1), (1,2), (2,0)}
full = {(u,v) for u in range(3) for v in range(3) if u != v}
for name, Z in (('one move 0->1', {(0,1)}), ('cycle 0->1->2->0', cyc), ('all moves', full)):
    print(name)
    for fall in (None, ('z',0), ('z',1), ('x',0), ('x',1)):
        print('  rods fall', fall, ' best start', run(Z, fall, 'best'), ' low start', run(Z, fall, min), ' high start', run(Z, fall, max))
