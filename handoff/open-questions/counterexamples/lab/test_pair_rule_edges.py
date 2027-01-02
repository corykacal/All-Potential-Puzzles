#!/usr/bin/env python3
"""Edge cases of the claims about parts with pair contacts, and short versions of the searches that they survived.

Notes: research/bars/idle_loop.md, three_positions.md, long_plays.md, research/universal/curvature_rule.md, unwind.md.
Everything is rebuilt from the definitions.  No other program of the library is used.
Run from the root:  python -B lab/test_pair_rule_edges.py
"""
import random
from itertools import product, combinations
def path(k): return [(a,a+1) for a in range(k-1)]
def ring(k): return [(a,(a+1)%k) for a in range(k)]
class M:
    def __init__(s, tracks, bad, reads):
        """tracks: list of (number of places, edges). bad: dict (i,j)->set of pairs, i<j. reads: list of lists, place -> 0/1 for the first parts."""
        s.t=tracks; s.n=len(tracks); s.bad=bad; s.reads=reads
        s.nb=[[[] for _ in range(k)] for k,_ in tracks]
        for i,(k,e) in enumerate(tracks):
            for a,b in e: s.nb[i][a].append(b); s.nb[i][b].append(a)
        s.poses=[()]
        for i,(k,_) in enumerate(tracks):
            s.poses=[p+(a,) for p in s.poses for a in range(k) if all((p[j],a) not in bad.get((j,i),()) for j in range(i))]
        s.P=set(s.poses)
    def show(s,p): return tuple(r[p[i]] for i,r in enumerate(s.reads))
    def steps(s,p):
        for i in range(s.n):
            for b in s.nb[i][p[i]]:
                q=p[:i]+(b,)+p[i+1:]
                if q in s.P: yield i,q
def comps(V,nb):
    seen={};c=0
    for v in V:
        if v in seen: continue
        seen[v]=c;st=[v]
        while st:
            x=st.pop()
            for y in nb(x):
                if y not in seen: seen[y]=c;st.append(y)
        c+=1
    return c,seen
def exact(m,R):
    R=set(R); by={}
    for p in m.poses: by.setdefault(m.show(p),[]).append(p)
    if set(by)!=R: return False
    for v,ps in by.items():
        if comps(ps,lambda p:(q for _,q in m.steps(p) if m.show(q)==v))[0]!=1: return False
    seen={(m.show(p),m.show(q)) for p in m.poses for _,q in m.steps(p)}
    for v in R:
        for i in range(len(v)):
            w=v[:i]+(1-v[i],)+v[i+1:]
            if w in R and (v,w) not in seen: return False
    return True
def rank2(rows):
    piv={};r=0
    for x in rows:
        while x:
            h=x.bit_length()
            if h in piv: x^=piv[h]
            else: piv[h]=x;r+=1;break
    return r
def b1_by_comp(V,step):
    """step(p) yields (direction label i, q). Returns component map and list of first Betti numbers mod 2, one per component."""
    c,lab=comps(V,lambda p:(q for _,q in step(p)))
    E={};nv=[0]*c;ne=[0]*c;sq=[[] for _ in range(c)]
    for p in V:
        nv[lab[p]]+=1
        for i,q in step(p):
            if p<q: E[p,q]=ne[lab[p]];ne[lab[p]]+=1
    Vs=set(V)
    for p in V:
        S=[(i,q) for i,q in step(p) if p<q]
        for (i,q),(j,r) in combinations(S,2):
            if i!=j:
                t=list(p);t[i]=q[i];t[j]=r[j];t=tuple(t)
                if t in Vs: sq[lab[p]].append(sum(1<<E[min(a,b),max(a,b)] for a,b in((p,q),(p,r),(q,t),(r,t))))
    return c,lab,[ne[k]-nv[k]+1-rank2(sq[k]) for k in range(c)]
def mb1(m): return b1_by_comp(m.poses,m.steps)
def rule_steps(R):
    R=set(R)
    def f(v):
        for i in range(len(v)):
            w=v[:i]+(1-v[i],)+v[i+1:]
            if w in R: yield i,w
    return f
def rb1(R): return b1_by_comp(sorted(R),rule_steps(R))
def corner(R):
    """some three switches, others held fixed, with exactly seven of eight"""
    R=set(R)
    if not R: return None
    n=len(next(iter(R)))
    for v in R:
        for T in combinations(range(n),3):
            c=[tuple(v[i]^(i in T and bits[T.index(i)]) if i in T else v[i] for i in range(n)) for bits in product((0,1),repeat=3)]
            if sum(x in R for x in c)==7: return T,v
    return None
def fl(v,i): return v[:i]+(1-v[i],)+v[i+1:]
def median_ok(R):
    """every component of the graph of R is a median graph"""
    f=rule_steps(R);k,lab=comps(R,lambda v:(w for _,w in f(v)))
    for c in range(k):
        C=[v for v in R if lab[v]==c];d={}
        for s in C:
            D={s:0};q=[s]
            for x in q:
                for _,y in f(x):
                    if y not in D: D[y]=D[x]+1;q.append(y)
            d[s]=D
        for a,b,e in combinations(C,3):
            if sum(d[a][m]+d[m][b]==d[a][b] and d[b][m]+d[m][e]==d[b][e] and d[a][m]+d[m][e]==d[a][e] for m in C)!=1: return False
    return True
def parts(R,i):
    """regions (sets of settings) and walls (sets of settings with switch i off and on) of switch i"""
    S=set(R);n=len(next(iter(R)))
    nb=lambda v:(fl(v,j) for j in range(n) if j!=i and fl(v,j) in S)
    k,l=comps(R,nb);reg=[frozenset(v for v in R if l[v]==c) for c in range(k)]
    Wv=[v for v in R if fl(v,i) in S and v[i]==0]
    k,l=comps(Wv,lambda v:(w for w in nb(v) if fl(w,i) in S))
    return reg,[frozenset(v for v in Wv if l[v]==c) for c in range(k)]
def meets(S,i,a,j,b):
    """places (kind,set): region or wall. Common point of the complex."""
    (ka,A),(kb,B)=a,b
    if ka=='r' and kb=='r': return bool(A&B)
    if ka=='w' and kb=='r': return any(v in B and fl(v,i) in B for v in A)
    if ka=='r': return meets(S,j,b,i,a)
    return any(v[j]==0 and fl(v,j) in A and v in B and fl(v,i) in B for v in A)   # square with both directions
def build(R,short=False):
    R=sorted(R);S=set(R);n=len(R[0]);tr=[];rd=[];bad={};hid=[];plc=[]
    for i in range(n):
        reg,wal=parts(R,i);plc.append((reg,wal))
    vis=[];
    for i in range(n): tr.append((2,path(2)))
    own={}
    for i in range(n):
        reg,wal=plc[i]
        if short and len(wal)<=1: 
            own[i]=(i,{next(iter(r))[i]:('r',r) for r in reg});continue
        P=[('r',r) for r in reg]+[('w',w) for w in wal];e=[]
        for a,w in enumerate(wal):
            for v in(next(iter(w)),): e+= [(len(reg)+a,next(x for x,r in enumerate(reg) if u in r)) for u in(v,fl(v,i))]
        own[i]=(len(tr),dict(enumerate(P)));tr.append((len(P),e))
        x=own[i][0]
        for a,p in enumerate(P):
            if p[0]=='r':
                val=next(iter(p[1]))[i];bad.setdefault((i,x),set()).add((1-val,a))
    for i,j in combinations(range(n),2):
        (x,P),(y,Q)=own[i],own[j]
        for a in range(tr[x][0]):
            for b in range(tr[y][0]):
                if a not in P or b not in Q or not meets(S,i,P[a],j,Q[b]):
                    if x<y: bad.setdefault((x,y),set()).add((a,b))
                    else: bad.setdefault((y,x),set()).add((b,a))
    if short:   # value never shown by a switch that stands for itself must collide with every place of some other part
        for i,(x,P) in own.items():
            if x==i:
                for a in(0,1):
                    if a not in P:
                        for y in range(len(tr)):
                            if y!=x:
                                for b in range(tr[y][0]): bad.setdefault((min(x,y),max(x,y)),set()).add((a,b) if x<y else (b,a))
    return M(tr,bad,[[0,1]]*n),sum(len(w) for _,w in plc),max((len(p[1]) for p in plc)),tr
def cubes(R):
    S=set(R);n=len(R[0]);t=0
    for v in R:
        for r in range(n+1):
            for T in combinations([i for i in range(n) if v[i]==0],r):
                if all(tuple(1 if i in T and b[T.index(i)] else v[i] for i in range(n)) in S for b in product((0,1),repeat=r)): t+=2**r
    return t
def check(R):
    R=sorted(R);n=len(R[0]);m,w,_,tr=build(R);k,_,b=rb1(R)
    assert exact(m,R),('exact',R)
    K,_,B=mb1(m);assert K==k and not any(B),('loop',R,B)
    assert sum(t[0] for t in tr)==2*n+2*w+n*k,('positions',R)
    assert len(m.poses)==cubes(R),('poses',R)
    if k==1:
        m,_,_,tr=build(R,True);e=exact(m,R)
        if n>=2:
            assert e and mb1(m)[0]==1 and mb1(m)[2]==[0],('short',R)
        else: assert not e or len({v for v in R}) == 2


t2, r2 = (2, path(2)), [0, 1]
S3 = list(product((0, 1), repeat=3))
LOCK = [v for v in S3 if any(v)]


def four_cycle_filled(m, cycle):
    """First Betti number of the filled poses when one further four-cycle is filled as well."""
    E = {}
    for p in m.poses:
        for _, q in m.steps(p):
            if p < q:
                E[p, q] = len(E)
    rows = []
    for p in m.poses:
        for (i, q), (j, r) in combinations([(i, q) for i, q in m.steps(p) if p < q], 2):
            if i != j:
                t = list(p); t[i] = q[i]; t[j] = r[j]; t = tuple(t)
                if t in m.P:
                    rows.append([(p, q), (p, r), (q, t), (r, t)])
    rows.append(list(zip(cycle, cycle[1:] + cycle[:1])))
    return len(E) - len(m.poses) + 1 - rank2([sum(1 << E[min(e), max(e)] for e in row) for row in rows])


def idle_loop():
    m = M([t2, t2, t2, (4, ring(4))], {(0, 3): {(0, 0)}, (1, 3): {(0, 1)}, (2, 3): {(0, 2), (0, 3)}}, [r2] * 3)
    assert exact(m, LOCK) and mb1(m)[2] == [1]
    assert four_cycle_filled(m, [(1, 1, 1, a) for a in range(4)]) == 0
    print("idle_loop: a dial with four places has one loop, and none if its own four places count as a square")
    lock = M([t2, (3, path(3)), (3, path(3))], {(0, 1): {(0, 0)}, (0, 2): {(0, 0)}, (1, 2): {(1, 1)}},
             [[0, 1], [0, 0, 1], [0, 0, 1]])
    assert exact(lock, LOCK) and mb1(lock)[2] == [1]
    for v in LOCK:
        F = [p for p in lock.poses if lock.show(p) == v]
        assert sum(1 for p in F for _, q in lock.steps(p) if q in F and p < q) == len(F) - 1
    print("idle_loop: in the smallest lock the poses of each setting form a tree, so the loop must change switches")
    R = [(0,0,0,0), (0,0,1,0), (0,0,1,1), (0,1,0,0), (0,1,0,1), (0,1,1,0), (1,0,0,0), (1,0,0,1)]
    assert {v[1:] for v in R} == set(S3) - {(1, 1, 1)} and corner(R) is None
    check(R)
    print("idle_loop: eight settings of four switches show seven of eight on the last three, and no loop is hidden")


def seven_switches():
    A, B, C, D = "01100", "00101", "00011", "01010"
    bridge = ["10101", "10100", "10000", "10010", "11010"]
    base = [A, "01101", B, "01110", "01111", "00111", D, "01011", C] + bridge
    x = [A, "01101", B] + bridge + [D, "01011", C]
    y = [A, "01110", D] + bridge[::-1] + [B, "00111", C]
    R = [b + "00" for b in base] + [b + "10" for b in x] + [b + "01" for b in y] + [A + "11", C + "11"]
    R = [tuple(map(int, r)) for r in R]
    assert len(set(R)) == 38 and corner(R) is None and rb1(R)[2] == [1]
    seven = [T for T in combinations(range(7), 3) if len({tuple(v[i] for i in T) for v in R}) == 7]
    assert (0, 5, 6) in seven and len(seven) == 9
    print("bridge_gates: no corner, yet", len(seven), "triples of switches show seven of eight when the others may vary:", seven)


def relay():
    t3 = (3, path(3))
    m = M([t2, t2, t2, t3, t3, t2], {(0, 3): {(0, 0)}, (0, 4): {(0, 0)}, (1, 3): {(0, 2)}, (2, 4): {(0, 2)},
                                     (3, 5): {(1, 0)}, (4, 5): {(1, 1)}}, [r2] * 3)
    assert exact(m, LOCK)
    assert not any(0 < a < m.t[i][0] - 1 and 0 < b < m.t[j][0] - 1 for (i, j), s in m.bad.items() for a, b in s)
    print("three_position_hardness: the lock with one relay bar is exact and no stud joins two middle places")


def small_cases():
    assert build([(0,)], True)[0].poses == [(0,), (1,)] and exact(build([(0,)])[0], [(0,)])
    print("median_machine: one switch that is always off still needs a second part")
    S = [(0,0,0), (1,0,0), (1,1,0), (1,1,1), (0,1,1)]
    grid = rule_steps(S)
    assert comps(S, lambda v: (w for _, w in grid(v)))[0] == 1
    cut = [v for v in S if v[0] == 0]
    assert comps(cut, lambda v: (w for _, w in rule_steps(cut)(v)))[0] == 2
    print("box_pieces: a connected set of poses that is not a whole component can fall into two parts for two places")
    P = {(0,), (2,)}
    assert all(tuple([sorted(x + y + z)[1]]) in P for x in P for y in P for z in P)
    print("corner_contacts: the places 0 and 2 without 1 are closed under medians and not joined")


def cost():
    best = [max([n * (L - 2 * n - 1) for n in range(L // 2)] + [0]) for L in range(400)]
    assert all(best[L] == (L - 1) ** 2 // 8 for L in range(1, 400))
    low = [L for L in range(1, 400) if 10 * best[L] < L * L]
    assert low == [1, 2, 3, 4, 5, 6, 7, 8, 9, 11]
    print("unwind_cost: n up, q up, n down forces floor((L-1)^2/8) questions, below L^2/10 only for L in", low)


def rebuild():
    c = 0
    for n in (1, 2, 3):
        V = list(product((0, 1), repeat=n))
        for m in range(1, 1 << (1 << n)):
            R = [V[i] for i in range(1 << n) if m >> i & 1]
            if corner(R) is None and median_ok(R):
                check(R); c += 1
    rng, d = random.Random(4), 0
    while d < 150:
        n = rng.choice((4, 5)); V = list(product((0, 1), repeat=n)); R = [rng.choice(V)]
        for _ in range(40):
            v = rng.choice(V) if rng.random() < .15 else fl(rng.choice(R), rng.randrange(n))
            if v not in R and corner(R + [v]) is None and median_ok(R + [v]):
                R.append(v)
        check(R); d += 1
    print("median_machine: rebuilt for all", c, "rules on one to three switches and", d, "random ones on four and five")


if __name__ == "__main__":
    idle_loop(); seven_switches(); relay(); small_cases(); cost(); rebuild()
    print("all checks passed")
