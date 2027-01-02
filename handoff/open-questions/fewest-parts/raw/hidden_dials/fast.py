"""k switches, hidden parts with given sizes; lazy connectivity. usage fast.py k sizes flags [hosts] [full list] [limit s] [free single]"""
import sys,time,ctypes,os
import numpy as np
from itertools import product,combinations
from pysat.solvers import Solver
lib=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'comp.so'))
P=lambda a:a.ctypes.data_as(ctypes.c_void_p)
def solve(k,sizes,circ,host=(),full=(),limit=3000,verbose=True,extra=None,maxc=40,solver='cadical153'):
    m=len(sizes);nv=[0]
    def new(): nv[0]+=1; return nv[0]
    S=Solver(solver)
    dem={(b,p,i):new() for b in range(m) for p in range(sizes[b]) for i in range(k)}
    col={}
    for a,b in combinations(range(m),2):
        for p in range(sizes[a]):
            for q in range(sizes[b]): col[a,p,b,q]=new()
    poses=list(product(*map(range,sizes)));idx={h:n for n,h in enumerate(poses)};N=len(poses)
    nbt=-np.ones((N,2*m),dtype=np.int32)
    for n,h in enumerate(poses):
        for b in range(m):
            for e,d in enumerate((1,-1)):
                q=h[b]+d
                if circ[b]:q%=sizes[b]
                elif not 0<=q<sizes[b]:continue
                if q!=h[b]:nbt[n,2*b+e]=idx[h[:b]+(q,)+h[b+1:]]
    leg=[];need=[]
    for h in poses:
        l=new();leg.append(l)
        cs=[col[a,h[a],b,h[b]] for a,b in combinations(range(m),2)]
        for c in cs:S.add_clause([-l,-c])
        S.add_clause([l]+cs);S.add_clause([-l]+[dem[b,h[b],i] for b in range(m) for i in range(k)])
        r=[]
        for i in range(k):
            x=new();r.append(x);ds=[dem[b,h[b],i] for b in range(m)]
            for d in ds:S.add_clause([-d,x])
            S.add_clause([-x]+ds)
        need.append(r)
    Ys=[Y for r in range(1,k+1) for Y in combinations(range(k),r)]
    Ym=np.array([sum(1<<i for i in Y) for Y in Ys],dtype=np.int32)
    free={(b,p):new() for b in range(m) for p in range(sizes[b])}
    for (b,p),f in free.items():
        for i in range(k):S.add_clause([-f,-dem[b,p,i]])
        S.add_clause([f]+[dem[b,p,i] for i in range(k)])
    inn={}
    def I(Y,n):
        if (Y,n) not in inn:
            x=new();inn[Y,n]=x
            bad=[need[n][i] for i in range(k) if i not in Y]
            S.add_clause([-x,leg[n]])
            for z in bad:S.add_clause([-x,-z])
            S.add_clause([x,-leg[n]]+bad)
            for b,pr in full:            # a full dial serves no group disjoint from its pair
                if not set(pr)&set(Y):S.add_clause([-x,free[b,poses[n][b]]])
        return inn[Y,n]
    for i in range(k):S.add_clause([I((i,),n) for n in range(N)])
    for b,i,p in host:
        S.add_clause([dem[b,p,i]]);S.add_clause([I((i,),n) for n,h in enumerate(poses) if h[b]==p])
    if extra:extra(S,dem,col,free,poses,I)
    t=time.time();it=0;ts=0;out=np.zeros(4000000,dtype=np.int32)
    vneed=np.array(need,dtype=np.int64)-1;vleg=np.array(leg,dtype=np.int64)-1;w=(1<<np.arange(k))
    tag=f"{k} {sizes} {''.join('o' if c else '-' for c in circ)} host={list(host)}"
    seen=set()
    while True:
        it+=1;s=time.time();ok=S.solve();ts+=time.time()-s
        if not ok:
            if verbose:print('UNSAT',tag,'iters',it,round(time.time()-t,1),round(ts,1),flush=True)
            return None
        M=np.array(S.get_model())>0
        D=(M[vneed]*w).sum(1).astype(np.int32);L=M[vleg].astype(np.uint8)
        no=lib.cuts(N,2*m,P(nbt),P(L),P(D),len(Ys),P(Ym),maxc,len(out),P(out))
        if no==0:
            if verbose:print('SAT',tag,'iters',it,round(time.time()-t,1),flush=True)
            val=lambda v:bool(M[v-1])
            return ([[[i for i in range(k) if val(dem[b,p,i])] for p in range(sizes[b])] for b in range(m)],sorted(c for c in col if val(col[c])))
        j=0;rec=out[:no].tolist()
        while j<no:
            y,u,o,ln=rec[j:j+4];sep=rec[j+4:j+4+ln];j+=4+ln;Y=Ys[y]
            S.add_clause([-I(Y,u),-I(Y,o)]+[I(Y,v) for v in sep])
        if time.time()-t>limit:
            if verbose:print('TIMEOUT',tag,'iters',it,round(ts,1),flush=True)
            return 'timeout'
if __name__=='__main__':
    k=int(sys.argv[1]);sizes=list(map(int,sys.argv[2].split(',')));circ=[c=='o' for c in sys.argv[3]]
    host=eval(sys.argv[4]) if len(sys.argv)>4 else ()
    full=eval(sys.argv[5]) if len(sys.argv)>5 else ()
    lim=float(sys.argv[6]) if len(sys.argv)>6 else 500
    r=solve(k,sizes,circ,host,full,lim)
    if r and r!='timeout':
        for d in r[0]:print(d)
        print(r[1])
