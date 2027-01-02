"""as vis.py, N free, with symmetry breaking. python3 vis2.py k z ones images alive seed ; ones = number of bars with one off place"""
import sys,time,random
from itertools import product,combinations
from pysat.solvers import Solver
def run(k,z,ones=0,images=20,alive=0,seed=0,T=3,quiet=0,pre=None,incomp=1,maxbad=12,per=3,solver='cadical153'):
    rnd=random.Random(seed); m=k+z; t0=time.time(); S=Solver(solver); n=[0]
    off=[1]*ones+[2]*(k-ones); places=off+[T]*z
    def nv(): n[0]+=1; return n[0]
    X={}
    for b,c in combinations(range(m),2):
        for a in range(places[b]):
            for e in range(places[c]): X[b,a,c,e]=X[c,e,b,a]=nv()
    if pre: pre(S,X,nv)
    def lexle(A,B):  # A<=B
        eq=None
        for a,b in zip(A,B):
            S.add_clause(([-eq] if eq else [])+[-a,b])
            e=nv()
            # e <- eq & a==b
            S.add_clause(([-eq] if eq else [])+[e,a,b]); S.add_clause(([-eq] if eq else [])+[e,-a,-b]); eq=e
    row=lambda b:[X[b,a,c,e] for c in range(k,m) for a in range(places[b]) for e in range(T)]
    if z:
        for b in range(k-1):
            if off[b]==off[b+1]: lexle(row(b),row(b+1))
    if incomp:
        def notsub(b,a,a2): # K(b,a) not subset of K(b,a2)
            l=[]
            for c in range(m):
                if c!=b:
                    for e in range(places[c]):
                        v=nv(); S.add_clause([-v,X[b,a,c,e]]); S.add_clause([-v,-X[b,a2,c,e]]); l.append(v)
            S.add_clause(l)
        for b in range(ones,m):
            for a in range(places[b]-1): notsub(b,a,a+1); notsub(b,a+1,a)
    def pose_exists(fix,ban):
        w=[[nv() for a in range(places[b])]+([nv()] if b<k else []) for b in range(m)]
        for b in range(m): S.add_clause(w[b])
        for b,a in fix: S.add_clause([w[b][a]])
        for b,a in ban: S.add_clause([-w[b][a]])
        for b,c in combinations(range(m),2):
            for a in range(places[b]):
                for e in range(places[c]): S.add_clause([-w[b][a],-w[c][e],-X[b,a,c,e]])
        for b in range(m):
            for a,e in combinations(range(len(w[b])),2): S.add_clause([-w[b][a],-w[b][e]])
    if alive:
        for c in range(k if alive==1 else 0,m):
            for a in range(places[c]):
                for i in range(k):
                    if i!=c: pose_exists([(c,a)],[(i,off[i])])
    size=[o+1 for o in off]+[T]*z
    poses=list(product(*map(range,size))); idx={p:j for j,p in enumerate(poses)}
    nb=[[idx[p[:b]+(p[b]+e,)+p[b+1:]] for b in range(m) for e in (-1,1) if 0<=p[b]+e<size[b]] for p in poses]
    dem=[sum(1<<i for i in range(k) if p[i]==off[i]) for p in poses]
    xs=[[X[b,p[b],c,p[c]] for b,c in combinations(range(m),2) if p[b]<places[b] and p[c]<places[c]] for p in poses]
    L=[nv() for p in poses]
    for j in range(len(poses)):
        if dem[j]==0: S.add_clause(xs[j])
        for x in xs[j]: S.add_clause([-L[j],-x])
        S.add_clause([L[j]]+xs[j])
    for i in range(k): S.add_clause([L[j] for j in range(len(poses)) if dem[j]==1<<i])
    full=(1<<k)-1; it=cuts=0
    Ys=sorted(range(1,full+1),key=lambda y:(bin(y).count('1'),y)); seen=set()
    while S.solve():
        it+=1; M=S.get_model(); leg={j for j in range(len(poses)) if M[L[j]-1]>0}
        bad=0
        for Y in Ys:
            left={j for j in leg if dem[j]&~Y==0};comps=[]
            while left:
                st=[left.pop()];c=set(st)
                while st:
                    for v in nb[st.pop()]:
                        if v in left: left.discard(v);c.add(v);st.append(v)
                comps.append(c)
            if len(comps)>1:
                comps.sort(key=len); big=comps[-1]
                for c in comps[:-1][:per]:
                    bd=[r for r in {r for a in c for r in nb[a]}-c if dem[r]&~Y==0]
                    p=min(c,key=lambda j:(bin(dem[j]).count('1'),rnd.random())); q=min(big,key=lambda j:(bin(dem[j]).count('1'),rnd.random()))
                    for t in range(images+1):
                        l=[p,q]+bd
                        if t:
                            A=list(range(ones));rnd.shuffle(A);B=list(range(ones,k));rnd.shuffle(B);pv=A+B;ph=list(range(z));rnd.shuffle(ph);fh=[rnd.random()<.5 for _ in range(z)]
                            out=[]
                            for j in l:
                                pp=poses[j]; qq=[0]*m
                                for b in range(k): qq[pv[b]]=pp[b]
                                for b in range(z): qq[k+ph[b]]=(T-1-pp[k+b]) if fh[b] else pp[k+b]
                                out.append(idx[tuple(qq)])
                            l=out
                        S.add_clause([-L[l[0]],-L[l[1]]]+[L[r] for r in l[2:]]); cuts+=1
                    bad+=1
            if bad>=maxbad: break
        if not bad:
            col=[key for key in X if M[X[key]-1]>0 and key[0]<key[2]]
            print("SAT",k,z,ones,it,cuts,round(time.time()-t0,1)); print(col,flush=True); return col
        if not quiet and it%100==0: print(it,cuts,round(time.time()-t0),flush=True)
    print("UNSAT",k,z,ones,it,cuts,round(time.time()-t0,1),flush=True)
if __name__=="__main__": run(*map(int,sys.argv[1:]))
