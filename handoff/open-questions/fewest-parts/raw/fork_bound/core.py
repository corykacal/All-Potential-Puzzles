"""P given as n and strict relation set. good(P,k): SAT for a Q=intersection of k linear extensions of P,
interval preserving, with constants c(x,y)=minimal stage satisfying composition rules."""
import random,sys,time
from pysat.solvers import Cadical153
def closure(n,rel):
    up=[0]*n
    for a,b in rel: up[a]|=1<<b
    for k in range(n):
        for i in range(n):
            if up[i]>>k&1: up[i]|=up[k]
    return up
def randP(n,p,rng,perm=None):
    """random plane, random interval-preserving suborder"""
    perm=perm or rng.sample(range(n),n)
    Q=[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)]
    P=[r[:] for r in Q]
    def kill(x,y):
        st=[(x,y)]
        while st:
            x,y=st.pop()
            if not P[x][y]: continue
            P[x][y]=False
            # all a<=x<y<=b die
            for a in range(x+1):
                if a==x or P[a][x] or Q[a][x]:
                    for b in range(y,n):
                        if (b==y or Q[y][b]) and P[a][b]: st.append((a,b))
            # every z between: one of the halves dies
            for z in range(x+1,y):
                if P[x][z] and P[z][y]: st.append((x,z) if rng.random()<.5 else (z,y))
    pairs=[(i,j) for i in range(n) for j in range(n) if Q[i][j]]
    rng.shuffle(pairs)
    for (i,j) in pairs:
        if rng.random()<p: kill(i,j)
    return perm,P
def check_ip(n,P,Q):
    for x in range(n):
        for y in range(n):
            if P[x][y]:
                assert Q[x][y]
                for z in range(n):
                    if Q[x][z] and Q[z][y]: assert P[x][z] and P[z][y]
            for z in range(n):
                if P[x][z] and P[z][y]: assert P[x][y]
def minima(n,P): return [y for y in range(n) if not any(P[x][y] for x in range(n))]
def solve(n,P,k,mode='good',budget=None,separate=False,fix=()):
    """mode 'dim': intersection equals P; 'ip': interval preserving; 'good': plus constants"""
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    S=Cadical153()
    L=[]
    for t in range(k):
        v={}
        for i in range(n):
            for j in range(i):
                w=nv(); v[j,i]=w; v[i,j]=-w
        L.append(v)
        for i in range(n):
            for j in range(n):
                if i!=j and P[i][j]: S.add_clause([v[i,j]])
                for l in range(n):
                    if len({i,j,l})==3 and i<l and i<j: S.add_clause([-v[i,j],-v[j,l],-v[l,i]])
    for t,o in enumerate(fix):
        for a in range(n):
            for b in range(a+1,n): S.add_clause([L[t][o[a],o[b]]])
    q={}
    for i in range(n):
        for j in range(n):
            if i!=j:
                w=nv(); q[i,j]=w
                for t in range(k): S.add_clause([-w,L[t][i,j]])
                S.add_clause([w]+[-L[t][i,j] for t in range(k)])
    if separate:
        M=minima(n,P)
        for a in M:
            for b in M:
                if a!=b: S.add_clause([-q[a,b]])
    c={}
    if mode=='dim':
        for i in range(n):
            for j in range(n):
                if i!=j and not P[i][j]: S.add_clause([-q[i,j]])
    else:
        for x in range(n):
            for y in range(n):
                if P[x][y]:
                    for z in range(n):
                        if z!=x and z!=y and not(P[x][z] and P[z][y]): S.add_clause([-q[x,z],-q[z,y]])
        if mode=='good':
            M=minima(n,P)
            below=[[m for m in M if m==y or P[m][y]] for y in range(n)]
            for x in range(n):
                for y in range(n):
                    if x!=y and not P[x][y] and not P[y][x]:
                        cs=[]
                        for m in below[y]:
                            c[x,y,m]=nv(); cs.append(c[x,y,m])
                        S.add_clause([-q[x,y]]+cs)
                        for a in range(len(cs)):
                            for b in range(a): S.add_clause([-cs[a],-cs[b]])
            for x in range(n):
                for y in range(n):
                    if x==y or P[x][y] or P[y][x]: continue
                    for z in range(n):
                        if z in(x,y): continue
                        pre=[-q[x,z],-q[z,y]]
                        if P[y][z] or P[z][x]: continue
                        if P[z][y]:
                            # then xz new; c(x,z)=c(x,y)
                            if P[x][z]: continue
                            for m in below[y]:
                                if m in below[z]:
                                    S.add_clause(pre+[-c[x,y,m],c[x,z,m]])
                                else: S.add_clause(pre+[-c[x,y,m]])
                        else:
                            for m in below[y]: S.add_clause(pre+[-c[x,y,m],c[z,y,m]])
    r=S.solve()
    if not r: S.delete(); return None
    mod=set(l for l in S.get_model() if l>0)
    orders=[]
    for t in range(k):
        val=lambda i,j:(L[t][i,j] in mod) if L[t][i,j]>0 else (-L[t][i,j] not in mod)
        orders.append(sorted(range(n),key=lambda j:sum(val(i,j) for i in range(n) if i!=j)))
    con={(x,y):m for (x,y,m),w in c.items() if w in mod and q[x,y] in mod}
    S.delete()
    return orders,con
def fromcovers(names,cov):
    ix={c:i for i,c in enumerate(names)}
    up=closure(len(names),[(ix[a],ix[b]) for a,b in cov])
    n=len(names)
    return n,[[bool(up[i]>>j&1) for j in range(n)] for i in range(n)]
