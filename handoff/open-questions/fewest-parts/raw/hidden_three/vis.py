"""lock on k visible bars (2 off places + N) and z hidden bars of 3 places. python3 vis.py k z freeN seed images"""
import sys,time,random
from itertools import product,combinations
from pysat.solvers import Solver
def run(k,z,free=1,seed=0,images=10,T=3,pre=None,quiet=0,off=None):
    rnd=random.Random(seed); m=k+z; t0=time.time(); S=Solver('cadical153'); n=[0]
    off=off or [2]*k; size=[o+1 for o in off]+[T]*z
    def nv(): n[0]+=1; return n[0]
    X={}
    for b,c in combinations(range(m),2):
        for a in range(size[b]):
            for e in range(size[c]):
                X[b,a,c,e]=nv()
                if free and ((b<k and a==off[b]) or (c<k and e==off[c])): S.add_clause([-X[b,a,c,e]])
    if pre: pre(S,X,nv)
    poses=list(product(*map(range,size))); idx={p:j for j,p in enumerate(poses)}
    nb=[[idx[p[:b]+(p[b]+e,)+p[b+1:]] for b in range(m) for e in (-1,1) if 0<=p[b]+e<size[b]] for p in poses]
    dem=[sum(1<<i for i in range(k) if p[i]==off[i]) for p in poses]
    xs=[[X[b,p[b],c,p[c]] for b,c in combinations(range(m),2) if not(free and ((b<k and p[b]==off[b]) or (c<k and p[c]==off[c])))] for p in poses]
    L=[nv() for p in poses]
    for j in range(len(poses)):
        if dem[j]==0: S.add_clause(xs[j])
        for x in xs[j]: S.add_clause([-L[j],-x])
        S.add_clause([L[j]]+xs[j])
    for i in range(k): S.add_clause([L[j] for j in range(len(poses)) if dem[j]==1<<i])
    full=(1<<k)-1; it=cuts=0
    same=all(o==off[0] for o in off)
    def image(ps,pv,ph,fv,fh):
        out=[]
        for j in ps:
            p=poses[j]; q=[0]*m
            for b in range(k): q[pv[b]]=p[b]
            for b in range(z): q[k+ph[b]]=(size[-1]-1-p[k+b]) if fh[b] else p[k+b]
            out.append(idx[tuple(q)])
        return out
    while S.solve():
        it+=1; M=S.get_model(); leg={j for j in range(len(poses)) if M[L[j]-1]>0}
        bad=0
        for Y in sorted(range(1,full+1),key=lambda y:(bin(y).count('1'),y)):
            mem={j for j in leg if dem[j]&~Y==0}
            left=set(mem);comps=[]
            while left:
                st=[left.pop()];c=set(st)
                while st:
                    for v in nb[st.pop()]:
                        if v in left: left.discard(v);c.add(v);st.append(v)
                comps.append(c)
            if len(comps)>1:
                comps.sort(key=len); big=comps[-1]
                for c in comps[:-1][:3]:
                    bd=[r for r in {r for a in c for r in nb[a]}-c if dem[r]&~Y==0]
                    p=min(c,key=lambda j:bin(dem[j]).count('1')); q=min(big,key=lambda j:bin(dem[j]).count('1'))
                    for t in range(images+1 if same else 1):
                        if t==0: l=[p,q]+bd
                        else:
                            pv=list(range(k));ph=list(range(z));rnd.shuffle(pv);rnd.shuffle(ph)
                            l=image([p,q]+bd,pv,ph,None,[rnd.random()<.5 for _ in range(z)])
                        S.add_clause([-L[l[0]],-L[l[1]]]+[L[r] for r in l[2:]]); cuts+=1
                    bad+=1
            if bad>=12: break
        if not bad:
            col=[key for key in X if M[X[key]-1]>0 and not (M and 0)]
            print("SAT",k,z,"free" if free else "",it,cuts,round(time.time()-t0,1)); print(col,flush=True); return col
        if not quiet and it%200==0: print(it,cuts,round(time.time()-t0),flush=True)
    print("UNSAT",k,z,"free" if free else "",it,cuts,round(time.time()-t0,1),flush=True)
if __name__=="__main__":
    a=list(map(int,sys.argv[1:])); run(*a)
