"""Machines with pair contacts: poses, exactness, complexes. Written from the definitions, no use of lab code."""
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
