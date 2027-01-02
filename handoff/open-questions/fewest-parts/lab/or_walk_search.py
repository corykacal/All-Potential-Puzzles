"""search for weak locks: sizes of off parts, T parallel walk rounds. CEGAR over all-off poses."""
import sys,time,random
from itertools import combinations
from pysat.solvers import Solver
def search(sz,T,seed=0,verbose=1,limit=1e9,extra=None):
    k=len(sz);n=[0]
    def new(): n[0]+=1; return n[0]
    st={}
    for i,j in combinations(range(k),2):
        for a in range(sz[i]):
            for b in range(sz[j]): st[i,a,j,b]=st[j,b,i,a]=new()
    S=Solver('cadical195'); 
    for f in range(k):
        O=[j for j in range(k) if j!=f]
        P=[[ [new() for a in range(sz[j])] if j!=f else None for j in range(k)] for t in range(T)]
        for j in O:
            for t in range(T):
                S.add_clause(P[t][j])
                for a,b in combinations(range(sz[j]),2): S.add_clause([-P[t][j][a],-P[t][j][b]])
            S.add_clause([P[t][j][-1] for t in range(T)])
            for t in range(T-1):
                for a in range(sz[j]):
                    for b in range(sz[j]):
                        if abs(a-b)>1: S.add_clause([-P[t][j][a],-P[t+1][j][b]])
        for j,l in combinations(O,2):
            for a in range(sz[j]):
                for b in range(sz[l]):
                    s=st[j,a,l,b]
                    for t in range(T):
                        S.add_clause([-P[t][j][a],-P[t][l][b],-s])
                        if t+1<T:
                            S.add_clause([-P[t][j][a],-P[t+1][l][b],-s]); S.add_clause([-P[t+1][j][a],-P[t][l][b],-s])
    if extra: extra(S,st,new)
    # finder of transversals
    rng=random.Random(seed)
    def transversals(studs,want):
        out=[];
        C=Solver('cadical195')
        v={};m=0
        for i in range(k):
            for a in range(sz[i]): m+=1; v[i,a]=m
        for i in range(k):
            C.add_clause([v[i,a] for a in range(sz[i])])
            for a,b in combinations(range(sz[i]),2): C.add_clause([-v[i,a],-v[i,b]])
        for (i,a,j,b) in studs: C.add_clause([-v[i,a],-v[j,b]])
        while len(out)<want and C.solve():
            mod=set(x for x in C.get_model() if x>0)
            p=[next(a for a in range(sz[i]) if v[i,a] in mod) for i in range(k)]
            out.append(p); 
            # diversify: at least 2 changes
            C.add_clause([-v[i,p[i]] for i in range(k)])
        C.delete(); return out
    t0=time.time();it=0
    while time.time()-t0<limit:
        it+=1
        if not S.solve(): 
            if verbose: print(sz,T,'UNSAT',it,round(time.time()-t0,1),flush=True)
            return None
        mod=S.get_model()
        studs=[q for q,x in st.items() if q[0]<q[2] and mod[x-1]>0]
        tr=transversals(studs,8)
        if not tr:
            # minimise studs
            for q in list(studs):
                r=[x for x in studs if x!=q]
                if not transversals(r,1): studs=r
            if verbose: print(sz,T,'SAT',it,round(time.time()-t0,1),studs,flush=True)
            return studs
        for p in tr: S.add_clause([st[i,p[i],j,p[j]] for i,j in combinations(range(k),2)])
        if verbose>1 and it%200==0: print(it,len(studs),round(time.time()-t0,1),flush=True)
    print(sz,T,'limit',it,flush=True)
if __name__=='__main__':
    search(list(map(int,sys.argv[2].split(','))),int(sys.argv[1]),verbose=2)
