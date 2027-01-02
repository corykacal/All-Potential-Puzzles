"""Referee R9. Theorem 4 of B2/NOTE.md rebuilt from its text.  Every command is a shift of {1..N} x Z_2, so the information map pi
is a vector s in Z_2^N (an int).  At reading h the player must have s = 0.  Also compares with the |C|^k algorithm on the same kind of data."""
import random, collections, itertools
from R9_machines import atm_forever
def build(D,U,nq,n,init):
    T=[(q,p,x,q2,p+d,x2,i) for (q,x),l in D.items() for p in range(n) for i,(q2,x2,d) in enumerate(l) if 0<=p+d<n]
    names=[('H',q,p) for q in range(nq) for p in range(n)]+[('C',i,x) for i in range(n) for x in (0,1)]+[('T',j) for j in range(len(T))]
    bit={b:1<<i for i,b in enumerate(names)}
    vec=lambda *b: __import__('functools').reduce(lambda a,c:a^bit[c],b,0)
    edge=collections.defaultdict(dict)   # edge[reading][target] = list of shifts the player may choose from
    edge['h']['w']=[vec(('H',init[0],init[1]),*[('C',i,x) for i,x in enumerate(init[2])])]
    for b in (0,1):
        edge['w']['v%d'%b]=[vec(('T',j)) for j,t in enumerate(T) if not U[t[0]] or t[6]==b]
        edge['v%d'%b]['w']=[vec(('T',j),('H',t[0],t[1]),('H',t[3],t[4]),('C',t[1],t[2]),('C',t[1],t[5])) for j,t in enumerate(T)]
        edge['v%d'%b]['f0']=[vec(('T',j),('H',t[0],t[1]),('C',t[1],t[2])) for j,t in enumerate(T)]
    edge['w']['d0']=[vec(('H',q,p)) for q in range(nq) for p in range(n)]
    for i in range(n):
        edge['d%d'%i]['d%d'%(i+1) if i<n-1 else 'h']=[vec(('C',i,x)) for x in (0,1)]
        edge['f%d'%i]['f%d'%(i+1) if i<n-1 else 'h']=[0]+[vec(('C',i,x)) for x in (0,1)]
    return edge
def win(edge):
    opt={}; todo=[('h',0)]
    while todo:
        z=todo.pop()
        if z in opt: continue
        o,s=z; opt[z]=[[(g,s^v) for v in vs if not(g=='h' and s^v)] for g,vs in edge[o].items()]; todo+=[u for r in opt[z] for u in r]
    W=set(opt)
    while True:
        bad=[z for z in W if any(not any(u in W for u in r) for r in opt[z])]
        if not bad: return ('h',0) in W, len(opt)
        W.difference_update(bad)
def dist_home(edge):
    d={'h':0}
    while True:
        new={o:1+min(d[g] for g in e if g in d) for o,e in edge.items() if o not in d and any(g in d for g in e)}
        if not new: return d
        d.update(new)
def by_candidates(edge):
    """the |C|^k algorithm: at o the map must be the inverse of a product along a shortest path home"""
    d=dist_home(edge); K={'h':{0}}
    for o in sorted(d,key=d.get):
        if o=='h': continue
        g=min((g for g in edge[o] if g in d),key=lambda g:d[g]); K[o]={s^v for s in K[g] for v in edge[o][g]}
    W={(o,s) for o in K for s in K[o]}
    while True:
        bad=[(o,s) for o,s in W if any(not any((g,s^v) in W for v in vs) for g,vs in edge[o].items())]
        if not bad: return ('h',0) in W
        W.difference_update(bad)
if __name__=="__main__":
    rnd=random.Random(4); res=collections.Counter()
    for _ in range(400):
        nq=rnd.choice((2,2,3)); n=rnd.choice((1,2,2)); U=[rnd.random()<.5 for _ in range(nq)]
        D={(q,x):[(rnd.randrange(nq),rnd.randrange(2),rnd.choice((-1,0,1))) for _ in range(2 if U[q] and rnd.random()<.85 else rnd.choice((0,1,1,2)))] for q in range(nq) for x in (0,1)}
        init=(0,rnd.randrange(n),tuple(rnd.randrange(2) for _ in range(n))); a=atm_forever(D,U,n,init)
        e=build(D,U,nq,n,init); assert by_candidates(e)==a,(D,U,n,init); res[a]+=1
        top=max((v for g in e.values() for vs in g.values() for v in vs),default=0).bit_length()
        if top<=13: w,size=win(e); assert w==a; res['also by the full fixed point']+=1; res['most maps']=max(res['most maps'],size)
    print("Theorem 4, machines:",dict(res))
    # random small shift games, strongly connected, not coming from machines
    res=collections.Counter()
    for _ in range(20000):
        k=rnd.choice((2,3,4)); N=rnd.choice((1,2,3)); R=['h']+['r%d'%i for i in range(1,k)]; e={o:{} for o in R}
        for i in range(k): e[R[i]][R[(i+1)%k]]=[rnd.randrange(1<<N) for _ in range(rnd.choice((1,2,3)))]
        for _ in range(rnd.randrange(4)): o,g=rnd.choice(R),rnd.choice(R); e[o][g]=[rnd.randrange(1<<N) for _ in range(rnd.choice((1,2,3)))]
        a=win(e)[0]; assert a==by_candidates(e); res[a]+=1
    print("random shift games, fixed point against the |C|^k algorithm:",dict(res))
