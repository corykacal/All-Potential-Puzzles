from pysat.solvers import Cadical153
import itertools,sys,time
def solve(n,M,H,q,bip=False,loops=False):
    """vertices 0..n-1, both arrows between every distinct pair, exit from each. start 0 sheet 0.
    One positive walk of each kind; schedule non adaptive per positive record handled for q=1 only."""
    assert q==1
    B=H-1
    ar=[(u,v) for u in range(n) for v in range(n) if u!=v or loops]
    c=[0]
    def nv(): c[0]+=1; return c[0]
    X={(a,i,j):nv() for a in ar for i in range(M) for j in range(M)}
    s=Cadical153()
    for a in ar:
        for i in range(M):
            s.add_clause([X[a,i,j] for j in range(M)]); s.add_clause([X[a,j,i] for j in range(M)])
            for j,k in itertools.combinations(range(M),2): s.add_clause([-X[a,i,j],-X[a,i,k]]); s.add_clause([-X[a,j,i],-X[a,k,i]])
    # G[t][v][sheet] reached by all positive, E reached with a negative (forward closure); forbid both, at every t<=B
    G={};E={}
    for t in range(B+1):
        for v in range(n):
            for i in range(M): G[t,v,i]=nv();E[t,v,i]=nv(); s.add_clause([-G[t,v,i],-E[t,v,i]])
    s.add_clause([G[0,0,0]])
    for t in range(B):
        for (u,v) in ar:
            for i in range(M):
                for j in range(M):
                    x=X[(u,v),i,j]
                    s.add_clause([-G[t,u,i],-x,G[t+1,v,j]]); s.add_clause([-E[t,u,i],-x,E[t+1,v,j]])
                    s.add_clause([-G[t,v,j],-x,E[t+1,u,i]]); s.add_clause([-E[t,v,j],-x,E[t+1,u,i]])
    return s.solve()
t=time.time()
for name,n,lo in(('loop',1,True),('two stations',2,False),('K3',3,False),('K4',4,False),('K5',5,False)):
    for B in range(1,6):
        out=[]
        for M in range(1,8):
            if time.time()-t>200: break
            r=solve(n,M,B+1,1,loops=lo); out.append((M,r))
            if r: break
        print(name,'B',B,out,round(time.time()-t,1),flush=True)
