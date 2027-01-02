"""Exact SAT search for a three-tilt board on a grid with walls and caps.
Nodes: box B=(a,b,c). e(c,d): open edge. cap(c,d): a private dead-end cell."""
import itertools, sys, time, random
from pysat.solvers import Cadical153
DIR=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
OPP=[1,0,3,2,5,4]
def build(n,arcs,B,pads=None,T=3,symm=True):
    c=[0]
    def nv(): c[0]+=1; return c[0]
    cl=[]
    N=list(itertools.product(*map(range,B)))
    ins=set(N)
    def nb(p,d):
        q=tuple(p[k]+DIR[d][k] for k in range(3)); return q if q in ins else None
    E={}
    for p in N:
        for d in (0,2,4):
            q=nb(p,d)
            if q: E[p,d]=E[q,d+1]=nv()
    C={(p,d):nv() for p in N for d in range(6)}
    for k,v in C.items():
        if k in E: cl.append([-v,-E[k]])
    P={(j,p):nv() for j in range(n) for p in N}
    def one(xs,atleast=True):
        if atleast: cl.append(list(xs))
        # sequential amo
        prev=None
        for x in xs:
            s=nv(); cl.append([-x,s])
            if prev: cl.append([-prev,s]); cl.append([-prev,-x])
            prev=s
    for j in range(n):
        if pads: 
            for p in N: cl.append([P[j,p] if p==pads[j] else -P[j,p]])
        else: one([P[j,p] for p in N])
    isp={p:nv() for p in N}
    for p in N:
        for j in range(n): cl.append([-P[j,p],isp[p]])
        cl.append([-isp[p]]+[P[j,p] for j in range(n)])
        one([P[j,p] for j in range(n)],False)
    A=set(arcs)
    R={};F={}
    for i in range(n):
        for p in N:
            R[i,p]=nv()
            for d in range(6): F[i,p,d]=nv()   # in flight at p moving d (or about to move d from p)
        for p in N:
            r=R[i,p]
            cl.append([-P[i,p],r])
            for j in range(n):
                if j!=i and (i,j) not in A: cl.append([-r,-P[j,p]])
            for d in range(6):
                # settled at p not another pad -> may start moving
                cl.append([-r,isp[p],F[i,p,d]]); cl.append([-r,-P[i,p],F[i,p,d]])
                f=F[i,p,d]
                if (p,d) in E:
                    q=nb(p,d)
                    cl.append([-f,-E[p,d],F[i,q,d]])
                    cl.append([-f,E[p,d],C[p,d],r])
                else: cl.append([-f,C[p,d],r])
                cl.append([-f,-C[p,d],F[i,p,OPP[d]]])
    for (i,j) in arcs:
        D=[[nv() for d in range(6)] for t in range(T)]
        prev=None
        for t in range(T):
            one(D[t])
            G={(p,d):nv() for p in N for d in range(6)}
            W={p:nv() for p in N} if t<T-1 else None
            for p in N:
                for d in range(6):
                    start=[-P[i,p]] if t==0 else [-prev[p]]
                    cl.append(start+[-D[t][d],G[p,d]])
                    g=G[p,d]
                    cl.append([-g,-C[p,d]])
                    w=[W[p]] if W else [P[j,p]]
                    if (p,d) in E:
                        cl.append([-g,-E[p,d],G[nb(p,d),d]]); cl.append([-g,E[p,d]]+w)
                    else: cl.append([-g]+w)
            if W:
                for p in N: cl.append([-W[p],-isp[p],P[i,p]])
            prev=W
    return c[0],cl,(N,E,C,P)
def solve(n,arcs,B,pads=None,T=3,hint=None):
    nvv,cl,(N,E,C,P)=build(n,arcs,B,pads,T)
    S=Cadical153(bootstrap_with=cl)
    ok=S.solve()
    if not ok: return None
    m=set(x for x in S.get_model() if x>0)
    pd=[next(p for p in N if P[j,p] in m) for j in range(n)]
    ed=sorted(k for k,v in E.items() if v in m and k[1]%2==0)
    cp=sorted(k for k,v in C.items() if v in m)
    return pd,ed,cp
def slide(p,d,es,cs):
    while (p,d) in es:
        p=tuple(p[k]+DIR[d][k] for k in range(3))
    return p,((p,d) in cs)
def check(n,arcs,sol,T=3):
    """independent first-return simulator; returns dict i->{j:len}"""
    pd,ed,cp=sol
    es=set()
    for p,d in ed:
        es.add((p,d)); es.add((tuple(p[k]+DIR[d][k] for k in range(3)),OPP[d]))
    cs=set(cp); res={}
    for i in range(n):
        st=(pd[i],None); seen={st:0}; fr=[st]; fnd={}
        while fr:
            nx=[]
            for s in fr:
                p,c=s
                for d in range(6):
                    if c is not None and d!=OPP[c]: continue
                    q,cc=slide(p,d,es,cs)
                    t=(q,d if cc else None)
                    if t in seen: continue
                    seen[t]=seen[s]+1
                    if t[1] is None and q in pd and q!=pd[i]:
                        fnd[pd.index(q)]=seen[t]; continue
                    nx.append(t)
            fr=nx
        res[i]=fnd
    good=all(set(res[i])=={j for a,j in arcs if a==i} and all(v<=T for v in res[i].values()) for i in range(n))
    return good,res
if __name__=="__main__":
    K4=[(i,j) for i in range(4) for j in range(4) if i!=j]
    g5a=[(i,(i+d)%5) for i in range(5) for d in (1,2,3)]
    perm=[1,2,0,4,3]
    g5b=[(i,j) for i in range(5) for j in range(5) if i!=j and perm[i]!=j]
    name=sys.argv[1]; B=tuple(map(int,sys.argv[2].split(',')))
    n,arcs={'K4':(4,K4),'a':(5,g5a),'b':(5,g5b),'t5':(5,[(i,(i+d)%5) for i in range(5) for d in (1,2)])}[name]
    T=int(sys.argv[3]) if len(sys.argv)>3 else 3
    t=time.time(); s=solve(n,arcs,B,T=T)
    print(name,B,T,'SAT' if s else 'UNSAT',round(time.time()-t,1))
    if s: print(s); print(check(n,arcs,s,T))
