"""h3 search. python3 s.py k d s z  : m=d+s+z bars, hosts fixed"""
import sys,time
from itertools import product,combinations,permutations
from pysat.solvers import Solver
def run(k,d,s,z,T=3,verbose=1,extra=None,limit=None):
    assert k==2*d+s
    m=d+s+z; t0=time.time()
    S=Solver('cadical153'); n=[0]
    def nv(): n[0]+=1; return n[0]
    D=[[[nv() for i in range(k)] for a in range(T)] for b in range(m)]
    X={}
    for b,c in combinations(range(m),2):
        for a in range(T):
            for e in range(T): X[b,a,c,e]=nv()
    poses=list(product(range(T),repeat=m)); idx={p:j for j,p in enumerate(poses)}
    nb=[[idx[p[:b]+(p[b]+e,)+p[b+1:]] for b in range(m) for e in (-1,1) if 0<=p[b]+e<T] for p in poses]
    L=[nv() for p in poses]; P=[[nv() for i in range(k)] for p in poses]
    for j,p in enumerate(poses):
        xs=[X[b,p[b],c,p[c]] for b,c in combinations(range(m),2)]
        for x in xs: S.add_clause([-L[j],-x])
        S.add_clause([L[j]]+xs)
        for i in range(k):
            S.add_clause([-P[j][i]]+[D[b][p[b]][i] for b in range(m)])
            for b in range(m): S.add_clause([P[j][i],-D[b][p[b]][i]])
        S.add_clause([-L[j]]+P[j])
    R={}
    def inM(j,Y):
        if (j,Y) not in R:
            v=R[j,Y]=nv(); S.add_clause([-v,L[j]])
            for i in range(k):
                if not Y>>i&1: S.add_clause([-v,-P[j][i]])
        return R[j,Y]
    host=[]
    for b in range(d): host+=[(b,0),(b,T-1)]
    for b in range(d,d+s): host+=[(b,T-1)]
    for i,(b,a) in enumerate(host):
        S.add_clause([D[b][a][i]])
        if b<d:
            S.add_clause([inM(j,1<<i) for j,p in enumerate(poses) if p[b]==a])
            for a2 in range(1,T-1):
                for q in range(k): S.add_clause([-D[b][a2][q]])
        else:
            lits=[]
            for j,p in enumerate(poses):
                if p[b]==a: lits.append(inM(j,1<<i))
                elif p[b]>0:
                    v=nv(); S.add_clause([-v,inM(j,1<<i)]); S.add_clause([-v,D[b][p[b]][i]]); lits.append(v)
            S.add_clause(lits)
    if extra: extra(S,D,X,nv,m,k)
    it=0;cuts=0
    full=(1<<k)-1
    def addcut(C,Y,p,q):
        bd={r for c in C for r in nb[c]}-C
        S.add_clause([-L[p],-L[q]]+[P[p][i] for i in range(k) if not Y>>i&1]+[P[q][i] for i in range(k) if not Y>>i&1]+[inM(r,Y) for r in bd])
    while S.solve():
        it+=1
        M=set(x for x in S.get_model() if x>0)
        leg=[j for j in range(len(poses)) if L[j] in M]
        dm={j:sum(1<<i for i in range(k) if P[j][i] in M) for j in leg}
        bad=0
        for Y in range(1,full+1):
            mem={j for j in leg if dm[j]&~Y==0}
            if not mem: 
                print("empty?",Y); return
            comps=[];left=set(mem)
            while left:
                st=[left.pop()];c=set(st)
                while st:
                    u=st.pop()
                    for v in nb[u]:
                        if v in left: left.discard(v);c.add(v);st.append(v)
                comps.append(c)
            if len(comps)>1:
                comps.sort(key=len)
                for c in comps[:-1][:4]:
                    o=next(iter(comps[-1])); addcut(c,Y,next(iter(c)),o); cuts+=1; bad+=1
        if not bad:
            dem=[[ [i for i in range(k) if D[b][a][i] in M] for a in range(T)] for b in range(m)]
            col=[key for key in X if X[key] in M]
            if verbose: print(k,(d,s,z),"SAT",it,cuts,round(time.time()-t0,1)); print(dem); print(col,flush=True)
            return dem,col
        if verbose and it%200==0: print(it,cuts,round(time.time()-t0),flush=True)
    if verbose: print(k,(d,s,z),"UNSAT",it,cuts,round(time.time()-t0,1),flush=True)
    return None
def splits(k,m):
    return [(d,k-2*d,m-(k-d)) for d in range(k//2+1) if 0<=m-(k-d)]
if __name__=="__main__":
    k,m=int(sys.argv[1]),int(sys.argv[2]); T=int(sys.argv[3]) if len(sys.argv)>3 else 3
    for sp in splits(k,m): run(k,*sp,T=T)
