# Search: N bars, sizes n_i, pair rules, so that every legal vertex link is a cycle (closed surface), with a vertex of degree >=5.
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc
from itertools import product, combinations

def build(sizes, need=None, maxdeg=None):
    N=len(sizes)
    cnt=[0]
    def new():
        cnt[0]+=1; return cnt[0]
    cl=[]
    R={}
    for i,j in combinations(range(N),2):
        for a in range(sizes[i]):
            for b in range(sizes[j]):
                R[i,j,a,b]=new()
    L={}
    pts=list(product(*[range(s) for s in sizes]))
    for p in pts:
        v=new(); L[p]=v
        lits=[R[i,j,p[i],p[j]] for i,j in combinations(range(N),2)]
        for l in lits: cl.append([-v,l])
        cl.append([v]+[-l for l in lits])
    def shift(p,i,d):
        q=list(p); q[i]+=d
        if 0<=q[i]<sizes[i]: return tuple(q)
        return None
    # edges
    E={}
    for p in pts:
        for i in range(N):
            q=shift(p,i,1)
            if q is None: continue
            v=new(); E[p,i]=v
            cl.append([-v,L[p]]); cl.append([-v,L[q]]); cl.append([v,-L[p],-L[q]])
    def edge(p,i,d):
        q=shift(p,i,d)
        if q is None: return None
        return E[(p if d==1 else q),i]
    S={}
    for p in pts:
        for i,j in combinations(range(N),2):
            q=shift(p,i,1); r=shift(p,j,1)
            if q is None or r is None: continue
            s=shift(q,j,1)
            v=new(); S[p,i,j]=v
            for c in (p,q,r,s): cl.append([-v,L[c]])
            cl.append([v]+[-L[c] for c in (p,q,r,s)])
    def sq(p,i,di,j,dj):
        if i>j: i,di,j,dj=j,dj,i,di
        q=p
        if di==-1: q=shift(q,i,-1)
        if q is None: return None
        if dj==-1: q=shift(q,j,-1)
        if q is None: return None
        return S.get((q,i,j))
    # link: each available step has exactly two neighbours
    for p in pts:
        for i in range(N):
            for d in (1,-1):
                e=edge(p,i,d)
                if e is None: continue
                nb=[]
                for j in range(N):
                    if j==i: continue
                    for dd in (1,-1):
                        s=sq(p,i,d,j,dd)
                        if s is not None: nb.append(s)
                # exactly two if e
                for T in combinations(nb,3): cl.append([-a for a in T])   # at most two always fine since squares imply edge
                # at least two: any len-1 subset has one
                if len(nb)<2: cl.append([-e]); continue
                for T in combinations(nb,len(nb)-1): cl.append([-e]+list(T))
        # every legal vertex has at least one edge (no isolated points)
        es=[edge(p,i,d) for i in range(N) for d in (1,-1)]
        es=[x for x in es if x]
        cl.append([-L[p]]+es)
    return dict(N=N,sizes=sizes,cl=cl,R=R,L=L,E=E,S=S,new=new,cnt=cnt,pts=pts,edge=edge,sq=sq)

def links(P,sizes):
    """return dict vertex->list of link cycles"""
    N=len(sizes); P=set(P); res={}
    def sh(p,s):
        q=list(p); q[s[0]]+=s[1]; return tuple(q)
    for p in P:
        st=[(i,d) for i in range(N) for d in (1,-1) if sh(p,(i,d)) in P]
        adj={s:[t for t in st if t[0]!=s[0] and sh(sh(p,s),t) in P] for s in st}
        seen=set(); comps=[]
        for s in st:
            if s in seen: continue
            comp=[s]; seen.add(s)
            stack=[s]
            while stack:
                x=stack.pop()
                for y in adj[x]:
                    if y not in seen: seen.add(y); comp.append(y); stack.append(y)
            comps.append(comp)
        ok=all(len(adj[s])==2 for s in st)
        res[p]=(comps,ok)
    return res

def components(P):
    P=set(P); N=len(next(iter(P))) if P else 0
    seen=set(); out=[]
    for p in P:
        if p in seen: continue
        seen.add(p); st=[p]; comp=[]
        while st:
            x=st.pop(); comp.append(x)
            for i in range(N):
                for d in (1,-1):
                    q=x[:i]+(x[i]+d,)+x[i+1:]
                    if q in P and q not in seen: seen.add(q); st.append(q)
        out.append(comp)
    return out

def euler(comp):
    P=set(comp); N=len(comp[0]); tot=0
    for p in P:
        # cubes with lowest corner p
        up=[i for i in range(N) if p[:i]+(p[i]+1,)+p[i+1:] in P]
        for k in range(len(up)+1):
            for T in combinations(up,k):
                if all(tuple(p[i]+(1 if (i in U) else 0) for i in range(N)) in P for m in range(k+1) for U in combinations(T,m)):
                    tot+=(-1)**k
    return tot

def solve(sizes, p0=None, kind=None, verbose=True, solver='cadical153', seed=None):
    B=build(sizes)
    N=B['N']; s=Solver(name=solver,bootstrap_with=B['cl'])
    # require vertex of degree >=5 : either at fixed p0 with cycle 'kind' or anywhere
    if p0 is not None:
        steps=kind
        s.add_clause([B['L'][p0]])
        k=len(steps)
        for a in range(k):
            i,d=steps[a]; j,dd=steps[(a+1)%k]
            v=B['sq'](p0,i,d,j,dd)
            if v is None: return None
            s.add_clause([v])
    t=time.time(); it=0
    while True:
        r=s.solve()
        if not r:
            if verbose: print(sizes,p0,'UNSAT',round(time.time()-t,2),'iters',it)
            return None
        m=set(x for x in s.get_model() if x>0)
        P=[p for p in B['pts'] if B['L'][p] in m]
        lk=links(P,sizes)
        bad=[p for p in P if len(lk[p][0])!=1]
        if bad:
            it+=1
            for p in bad:
                # forbid this split: all 8 squares simultaneously
                comps=lk[p][0]; lits=[]
                P_=set(P)
                for c in comps:
                    for x in c:
                        for y in c:
                            if x<y and x[0]!=y[0]:
                                v=B['sq'](p,x[0],x[1],y[0],y[1])
                                if v and v in m: lits.append(v)
                s.add_clause([-v for v in lits])
            continue
        if verbose: print(sizes,p0,'SAT',round(time.time()-t,2),'iters',it)
        return P,{k:(v in m) for k,v in B['R'].items()}

if __name__=='__main__':
    n=int(sys.argv[1]); 
    K5=[(0,1),(1,1),(0,-1),(2,1),(3,1)]
    sizes=[n]*4
    for p0 in product(range(n),repeat=4):
        if not (1<=p0[0]<=n-2): continue
        if p0[0]>n-1-p0[0]: continue
        if any(x>n-2 for x in p0[1:]): continue
        if p0[2]>p0[3]: continue
        res=solve(sizes,p0,K5)
        if res:
            P,R=res
            cs=components(P)
            print(len(P),[ (len(c),euler(c)) for c in cs])
            print(P)
            break
