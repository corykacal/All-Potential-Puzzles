"""Antichain model: n two-position bars with studs only to long bars. Full encoding of 'no all-off pose'."""
import sys,time
from itertools import combinations,product
from pysat.solvers import Solver
def run(L,n,T,Tl,sym=True,direct=True):
    N=[0]
    def new(): N[0]+=1; return N[0]
    S=Solver('cadical195'); s=len(L)
    d={}
    for z,y in combinations(range(s),2):
        for a in range(L[z]):
            for b in range(L[y]):
                d[z,a,y,b]=new()
                if not direct: S.add_clause([-d[z,a,y,b]])
    u=[[[new() for a in range(L[z])] for z in range(s)] for i in range(n)]
    v=[[[new() for a in range(L[z])] for z in range(s)] for i in range(n)]
    for q in product(*map(range,L)):
        cl=[d[z,q[z],y,q[y]] for z,y in combinations(range(s),2)]
        for i in range(n):
            x=new(); cl.append(x)
            S.add_clause([-x]+[u[i][z][q[z]] for z in range(s)])
            S.add_clause([-x]+[v[i][z][q[z]] for z in range(s)])
        S.add_clause(cl)
    for f in list(range(n))+[('L',z) for z in range(s)]:
        TT=T if isinstance(f,int) else Tl
        Z=[z for z in range(s) if f!=('L',z)]
        P=[{z:[new() for _ in range(L[z])] for z in Z} for t in range(TT)]
        X=[{j:new() for j in range(n) if j!=f} for t in range(TT)]
        for t in range(TT):
            for z in Z:
                S.add_clause(P[t][z])
                for a,b in combinations(range(L[z]),2): S.add_clause([-P[t][z][a],-P[t][z][b]])
                if t+1<TT:
                    for a in range(L[z]):
                        for b in range(L[z]):
                            if abs(a-b)>1: S.add_clause([-P[t][z][a],-P[t+1][z][b]])
            for t2 in (t,t+1,t-1):
                if not 0<=t2<TT: continue
                for z,y in combinations(Z,2):
                    for a in range(L[z]):
                        for b in range(L[y]): S.add_clause([-P[t][z][a],-P[t2][y][b],-d[z,a,y,b]])
                for z in Z:
                    for a in range(L[z]):
                        for j in X[t]:
                            # u: position forces x_j=1 ; v: forces x_j=0
                            S.add_clause([-P[t][z][a],-u[j][z][a],X[t2][j]])
                            S.add_clause([-P[t][z][a],-v[j][z][a],-X[t2][j]])
        for z in Z: S.add_clause([P[t][z][-1] for t in range(TT)])
        for j in X[0]: S.add_clause([X[t][j] for t in range(TT)])   # top = 1
    t0=time.time(); r=S.solve()
    print('L',L,'n',n,'T',T,Tl,'SAT' if r else 'UNSAT',round(time.time()-t0,1),flush=True)
    if r:
        m=S.get_model(); g=lambda x:m[x-1]>0
        for i in range(n): print('  x%d'%i,'force1:',[(z,a) for z in range(s) for a in range(L[z]) if g(u[i][z][a])],'force0:',[(z,a) for z in range(s) for a in range(L[z]) if g(v[i][z][a])])
    return r
if __name__=='__main__':
    run(list(map(int,sys.argv[1].split(','))),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
