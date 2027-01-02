import sys,time,random
from itertools import product,combinations
from pysat.solvers import Solver
def solve(k,parts,Ymax=None,Ys=None,limit=3000,fixed_ok=(),verbose=True,unserved=()):
    """parts: list of (circ, [demand spec]); spec = tuple of switches (fixed), or '?' free demand.
    collisions are free variables. fixed_ok: pairs ((a,p),(b,q)) forced compatible."""
    m=len(parts); nv=[0]
    sizes=[len(p[1]) for p in parts]; circ=[p[0] for p in parts]
    def new(): nv[0]+=1; return nv[0]
    S=Solver('cadical153')
    dem={}
    for b in range(m):
        for p in range(sizes[b]):
            for i in range(k):
                v=new(); dem[b,p,i]=v
                sp=parts[b][1][p]
                if sp!='?': S.add_clause([v if i in sp else -v])
    col={}
    for a,b in combinations(range(m),2):
        for p in range(sizes[a]):
            for q in range(sizes[b]): col[a,p,b,q]=new()
    for (a,p),(b,q) in fixed_ok: S.add_clause([-col[a,p,b,q]])
    poses=list(product(*map(range,sizes))); idx={h:n for n,h in enumerate(poses)}
    nb=[]
    for h in poses:
        s=set()
        for b in range(m):
            for d in (1,-1):
                q=h[b]+d
                if circ[b]: q%=sizes[b]
                elif not 0<=q<sizes[b]: continue
                if q!=h[b]: s.add(idx[h[:b]+(q,)+h[b+1:]])
        nb.append(sorted(s))
    leg=[];need=[]
    for h in poses:
        l=new();leg.append(l)
        cs=[col[a,h[a],b,h[b]] for a,b in combinations(range(m),2)]
        for c in cs:S.add_clause([-l,-c])
        S.add_clause([l]+cs)
        S.add_clause([-l]+[dem[b,h[b],i] for b in range(m) for i in range(k)])
        r=[]
        for i in range(k):
            x=new();r.append(x);ds=[dem[b,h[b],i] for b in range(m)]
            for d in ds:S.add_clause([-d,x])
            S.add_clause([-x]+ds)
        need.append(r)
    if Ys is None: Ys=[Y for r in range(1,(Ymax or k)+1) for Y in combinations(range(k),r)]
    inn={}
    def I(Y,n):
        if (Y,n) not in inn:
            x=new();inn[Y,n]=x
            bad=[need[n][i] for i in range(k) if i not in Y]
            S.add_clause([-x,leg[n]])
            for z in bad:S.add_clause([-x,-z])
            S.add_clause([x,-leg[n]]+bad)
        return inn[Y,n]
    for i in range(k): S.add_clause([I((i,),n) for n in range(len(poses))])
    for Y in Ys:
        if len(Y)==1: continue
    for (b,g) in unserved:
        rest=tuple(i for i in range(k) if i not in g)
        for c in range(m):
            if c==b: continue
            for r in range(sizes[c]):
                P=[n for n,h in enumerate(poses) if h[c]==r]
                w=[I(rest,n) for n in P]
                for n in P: S.add_clause([-I(tuple(g),n)]+w)
    t=time.time();it=0
    while True:
        it+=1
        if not S.solve():
            if verbose:print('UNSAT',k,sizes,'iters',it,round(time.time()-t,1),flush=True)
            return None
        M=S.get_model();val=lambda v:M[v-1]>0
        D=[sum(1<<i for i in range(k) if val(need[n][i])) for n in range(len(poses))]
        L=[val(leg[n]) for n in range(len(poses))]
        cuts=0
        for Y in Ys:
            ym=sum(1<<i for i in Y)
            A={n for n in range(len(poses)) if L[n] and not D[n]&~ym}
            comps=[];left=set(A)
            while left:
                s=left.pop();C={s};st=[s]
                while st:
                    u=st.pop()
                    for v in nb[u]:
                        if v in left:left.discard(v);C.add(v);st.append(v)
                comps.append(C)
            if len(comps)>1:
                big=max(comps,key=len)
                for C in comps:
                    if C is big and len(comps)>2:continue
                    bd={v for u in C for v in nb[u]}-C
                    o=next(iter(A-C));cl=[I(Y,v) for v in bd]
                    for u in list(C)[:3]:
                        S.add_clause([-I(Y,u),-I(Y,o)]+cl)
                    cuts+=1
                if cuts>40:break
        if not cuts:
            if verbose:print('SAT',k,sizes,'iters',it,round(time.time()-t,1),flush=True)
            dd=[[tuple(i for i in range(k) if val(dem[b,p,i])) for p in range(sizes[b])] for b in range(m)]
            return dd,sorted(c for c in col if val(col[c]))
        if time.time()-t>limit:
            if verbose:print('TIMEOUT',k,sizes,it,flush=True)
            return 'timeout'
def show(r):
    if r and r!='timeout':
        for d in r[0]:print('  ',d)
        print('  ',r[1],flush=True)
def direct(i,j,n): return (True,[(i,),(j,)]+[()]*n)
def free(n,c=True): return (c,['?']*n)
