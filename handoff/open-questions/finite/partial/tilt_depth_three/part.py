import itertools, random, sys, time, math, warnings; warnings.filterwarnings("ignore")
from pysat.solvers import Cadical153
from t1 import randreg
def part(n,arcs,K,mono='all',indegree=None):
    """3 classes, internal arcs at each vertex <=K, no out-triple monochromatic"""
    S=Cadical153(); x=lambda v,c:3*v+c+1
    out=[[] for _ in range(n)]; nb=[[] for _ in range(n)]
    for i,j in arcs: out[i].append(j); nb[i].append(j); nb[j].append(i)
    for v in range(n):
        S.add_clause([x(v,c) for c in range(3)])
        for a,b in ((0,1),(0,2),(1,2)): S.add_clause([-x(v,a),-x(v,b)])
        for c in range(3):
            if len(out[v])==3 and mono: 
                S.add_clause([-x(w,c) for w in out[v]])
            for T in itertools.combinations(range(len(nb[v])),K+1):
                S.add_clause([-x(v,c)]+[-x(nb[v][t],c) for t in T])
    if not S.solve(): return None
    m=set(S.get_model()); return [next(c for c in range(3) if x(v,c) in m) for v in range(n)]
if __name__=="__main__":
    rng=random.Random(2)
    for n in range(5,16):
        bad={2:0,3:0}; ex={}
        t=time.time(); k=0
        while time.time()-t<6:
            k+=1; a=randreg(n,3,rng)
            for K in (2,3):
                if part(n,a,K) is None: bad[K]+=1; ex.setdefault(K,a)
        print(n,k,bad,{K:[[j for i,j in e if i==v] for v in range(n)] for K,e in ex.items()} if n<10 else '',flush=True)
    for n in range(7,20):
        b={2:[],3:[]}
        for D in itertools.combinations(range(1,n),3):
            a=[(i,(i+d)%n) for i in range(n) for d in D]
            for K in (2,3):
                if part(n,a,K) is None: b[K].append(D)
        print('circ',n,{K:(len(v),v[:6]) for K,v in b.items()},flush=True)
