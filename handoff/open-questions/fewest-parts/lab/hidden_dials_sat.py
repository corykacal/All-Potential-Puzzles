import sys,time
from itertools import product,combinations
from pysat.solvers import Solver
def solve(k,sizes,circ,host=None,limit=3000,verbose=True,Ysizes=None,nofar=False):
    """search hidden parts: sizes, circ flags. returns (demand, coll) or None"""
    m=len(sizes); nv=[0]
    def new(): nv[0]+=1; return nv[0]
    S=Solver('cadical153')
    dem={(b,p,i):new() for b in range(m) for p in range(sizes[b]) for i in range(k)}
    col={}
    for a,b in combinations(range(m),2):
        for p in range(sizes[a]):
            for q in range(sizes[b]): col[a,p,b,q]=new()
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
    Ys=[Y for r in range(1,k+1) for Y in combinations(range(k),r)]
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
    if host:
        for b,hs in enumerate(host):
            for (i,p) in hs:
                S.add_clause([dem[b,p,i]])
                S.add_clause([I((i,),n) for n,h in enumerate(poses) if h[b]==p])
                
    t=time.time();it=0
    while True:
        it+=1
        if not S.solve():
            if verbose:print('UNSAT',k,sizes,circ,'iters',it,round(time.time()-t,1),flush=True)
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
                if cuts>25:break
        if not cuts:
            if verbose:print('SAT',k,sizes,circ,'iters',it,round(time.time()-t,1),flush=True)
            return ([[[i for i in range(k) if val(dem[b,p,i])] for p in range(sizes[b])] for b in range(m)],
                    sorted(c for c in col if val(col[c])))
        if time.time()-t>limit:
            if verbose:print('TIMEOUT',k,sizes,it,flush=True)
            return 'timeout'
if __name__=='__main__':
    k=int(sys.argv[1]);sizes=list(map(int,sys.argv[2].split(',')));circ=[c=='o' for c in sys.argv[3]]
    host=None
    if len(sys.argv)>4:
        host=eval(sys.argv[4])
    r=solve(k,sizes,circ,host)
    if r and r!='timeout':
        for d in r[0]:print(d)
        print(r[1])
