"""partition mesh a x b x c into n trees, each pair joined by exactly one edge (K_n), rank must match"""
import sys,itertools,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def solve(dims,n,removed=(),tl=None):
    V=[p for p in itertools.product(*map(range,dims)) if p not in removed]
    E=[(p,q) for p in V for a in range(3) for q in [p[:a]+(p[a]+1,)+p[a+1:]] if q in set(V)]
    rank=len(E)-len(V)+1
    print(dims,n,'rank',rank,'need',(n-1)*(n-2)//2,flush=True)
    if rank!=(n-1)*(n-2)//2: return None
    cnt=itertools.count(1); S=Cadical153()
    x={(p,s):next(cnt) for p in V for s in range(n)}
    top=[0]
    def new(): return next(cnt)
    for p in V:
        S.add_clause([x[p,s] for s in range(n)])
        for s,t in itertools.combinations(range(n),2): S.add_clause([-x[p,s],-x[p,t]])
    # each pair at most one edge, at least one: y[e,s,t] directed merged
    y={}
    for s,t in itertools.combinations(range(n),2):
        L=[]
        for i,(p,q) in enumerate(E):
            v=new(); y[i,s,t]=v; L.append(v)
            S.add_clause([-x[p,s],-x[q,t],v]); S.add_clause([-x[p,t],-x[q,s],v])
            S.add_clause([-v,x[p,s],x[p,t]]);S.add_clause([-v,x[q,s],x[q,t]])
            S.add_clause([-v,-x[p,s],-x[q,s]]);S.add_clause([-v,-x[p,t],-x[q,t]])
        S.add_clause(L)
        # at most one: sequential
        pr=None
        for v in L:
            c=new(); S.add_clause([-v,c])
            if pr: S.add_clause([-pr,c]); S.add_clause([-pr,-v])
            pr=c
    # pairs exactly once => inside edges = |V|-n, so classes connected iff acyclic. lazily forbid cycles
    nb={p:[] for p in V}
    for p,q in E: nb[p].append(q); nb[q].append(p)
    # squares not inside one class
    for p in V:
        for a,b in ((0,1),(0,2),(1,2)):
            sq=[tuple(p[k]+(i if k==a else j if k==b else 0) for k in range(3)) for i in (0,1) for j in (0,1)]
            if all(q in nb for q in sq):
                for s in range(n): S.add_clause([-x[q,s] for q in sq])
    # symmetry: first vertex class ordering
    for i,p in enumerate(V[:n]): 
        for s in range(i+1,n): S.add_clause([-x[p,s]])
    t0=time.time();it=0
    while True:
        it+=1
        if not S.solve(): print('UNSAT',it,time.time()-t0); return False
        m=set(v for v in S.get_model() if v>0)
        at={p:s for p in V for s in range(n) if x[p,s] in m}
        bad=0
        for s in range(n):
            C=[p for p in V if at[p]==s]; seen=set()
            for r in C:
                if r in seen: continue
                comp=[r];seen.add(r)
                for p in comp:
                    for q in nb[p]:
                        if at[q]==s and q not in seen: seen.add(q);comp.append(q)
                if len(comp)<len(C):
                    bad=1
                    bd={q for p in comp for q in nb[p]}-set(comp)
                    o=next(q for q in C if q not in comp)
                    for ss in range(n): S.add_clause([-x[comp[0],ss],-x[o,ss]]+[x[q,ss] for q in bd])
        if not bad: print('SAT',it,time.time()-t0); return at
if __name__=='__main__':
    dims=tuple(map(int,sys.argv[1:4])); n=int(sys.argv[4])
    at=solve(dims,n)
    if at:
        for k in range(dims[2]):
            for j in range(dims[1]): print(' '.join('%2d'%at[i,j,k] for i in range(dims[0])))
            print()
