"""Mirror light: exact minimum positions via SAT, own encoding. usage cards k, cap t, self tests included."""
import itertools,sys,time
from pysat.solvers import Cadical153
def solve(k,t,m,pairs,indep=False):
    N=range(1,2**k); cnt=[0]; 
    def nv(): cnt[0]+=1; return cnt[0]
    X={(a,p):nv() for a in N for p in range(m)}
    Y={(a,p):nv() for a in N for p in range(m)} if indep else X
    mate=list(range(m))
    if not indep:
        for i in range(pairs): mate[2*i],mate[2*i+1]=2*i+1,2*i
    s=Cadical153()
    for a in N:
        for b in N:
            if not indep and b<a: continue
            lits=[(X[a,p],Y[b,mate[p]]) for p in range(m)]
            if a&b==0:
                for u,v in lits: s.add_clause([-u,-v])
            else:
                W=[]
                for u,v in lits:
                    z=nv(); s.add_clause([-z,u]); s.add_clause([-z,v]); s.add_clause([z,-u,-v]); W.append(z)
                s.add_clause(W)
                for c in itertools.combinations(W,t+1): s.add_clause([-x for x in c])
    return s.solve()
def reflected(k,t,m): return [p for p in range(m//2+1) if solve(k,t,m,p)]
t0=time.time()
for k,t,claim in((1,1,1),(2,1,4),(2,2,2),(3,1,9),(3,2,4),(3,3,3),(4,2,7),(4,3,5),(4,4,4)):
    print('reflected k',k,'cap',t,'claim',claim,'at claim pairs:',reflected(k,t,claim),'below:',reflected(k,t,claim-1) if claim>1 else '-',round(time.time()-t0,1),flush=True)
for k,t,claim in((1,1,1),(2,1,3),(3,1,7),(3,2,4),(4,2,6),(4,3,5),(4,4,4)):
    print('independent k',k,'cap',t,claim,solve(k,t,claim,0,True),solve(k,t,claim-1,0,True) if claim>1 else '-',round(time.time()-t0,1),flush=True)
