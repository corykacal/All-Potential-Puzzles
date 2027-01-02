"""python3 vis3.py k z ones images alive free [seed]
Lock on k visible bars (off places: `ones` bars have 1, the rest 2; then N) and z hidden bars of three places."""
import sys,time,random,ctypes
from itertools import product,combinations
import numpy as np
from pysat.solvers import Solver
lib=ctypes.CDLL('/root/w/hidden_three/cut.so')
def run(k,z,ones=0,images=20,alive=0,free=1,seed=0,T=3,quiet=0,pre=None,incomp=1,maxbad=12,per=3,sym=1,solver='cadical153',off=None,hid=None,exits=1):
    rnd=random.Random(seed); m=k+z; t0=time.time(); S=Solver(solver); n=[0]; tsolve=0
    off=off or [1]*ones+[2]*(k-ones); hid=hid or [T]*z; places=[o if free else o+1 for o in off]+hid
    size=[o+1 for o in off]+hid
    def nv(): n[0]+=1; return n[0]
    X={}
    for b,c in combinations(range(m),2):
        for a in range(places[b]):
            for e in range(places[c]): X[b,a,c,e]=X[c,e,b,a]=nv()
    if pre: pre(S,X,nv)
    def lexle(A,B):
        eq=None
        for a,b in zip(A,B):
            S.add_clause(([-eq] if eq else [])+[-a,b]); e=nv()
            S.add_clause(([-eq] if eq else [])+[e,a,b]); S.add_clause(([-eq] if eq else [])+[e,-a,-b]); eq=e
    row=lambda b:[X[b,a,c,e] for c in range(k,m) for a in range(places[b]) for e in range(places[c])]
    if z and sym:
        for b in range(k-1):
            if off[b]==off[b+1]: lexle(row(b),row(b+1))
    if incomp:
        def notsub(b,a,a2):
            l=[]
            for c in range(m):
                if c!=b:
                    for e in range(places[c]):
                        v=nv(); S.add_clause([-v,X[b,a,c,e]]); S.add_clause([-v,-X[b,a2,c,e]]); l.append(v)
            S.add_clause(l)
        for b in range(m):
            r=off[b] if b<k else places[b]
            if r>1:
                for a in range(r-1): notsub(b,a,a+1); notsub(b,a+1,a)
    def pose_exists(fix,ban):
        w=[[nv() for a in range(size[b])] for b in range(m)]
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
            for a in range(places[c] if c>=k else off[c]):
                for i in range(k):
                    if i!=c: pose_exists([(c,a)],[(i,off[i])])
    if exits:
        for y in range(k):
            for zz in range(k):
                if zz!=y: pose_exists([(y,off[y]),(zz,off[zz]-1)],[(i,off[i]) for i in range(k) if i!=y])
    arr=lambda l:(ctypes.c_int*len(l))(*l)
    N=lib.init(m,k,arr(size),arr(off))
    poses=list(product(*map(range,size))); st=[1]*m
    for b in range(m-2,-1,-1): st[b]=st[b+1]*size[b+1]
    dem=[lib.demand(j) for j in range(N)]
    L=[nv() for p in poses]
    pr=list(combinations(range(m),2))
    for j,p in enumerate(poses):
        xs=[X[b,p[b],c,p[c]] for b,c in pr if p[b]<places[b] and p[c]<places[c]]
        if dem[j]==0: S.add_clause(xs); S.add_clause([-L[j]])
        else:
            for x in xs: S.add_clause([-L[j],-x])
            S.add_clause([L[j]]+xs)
    for i in range(k): S.add_clause([L[j] for j in range(N) if dem[j]==1<<i])
    Ys=sorted(range(1,1<<k),key=lambda y:(bin(y).count('1'),y)); YA=(ctypes.c_uint*len(Ys))(*Ys)
    cap=4000000; out=(ctypes.c_int*cap)(); it=cuts=0
    if not quiet: print("built",round(time.time()-t0,1),flush=True)
    groups={}
    for b in range(k): groups.setdefault(off[b],[]).append(b)
    La=np.array(L)-1
    while True:
        t1=time.time(); r=S.solve(); tsolve+=time.time()-t1
        if not r: break
        it+=1; M=np.array(S.get_model()); leg=(M[La]>0).astype(np.uint8).tobytes()
        w=lib.cuts(leg,YA,len(Ys),maxbad,per,cap,out,rnd.getrandbits(31))
        if w==0:
            col=[key for key in X if M[X[key]-1]>0 and key[0]<key[2]]
            print("SAT",k,z,ones,"free",free,it,cuts,round(time.time()-t0,1)); print(col,flush=True); return col
        i=0
        while i<w:
            nb=out[i+3]; l=out[i+1:i+3]+out[i+4:i+4+nb]; i+=4+nb
            l=np.array(l); ds=[(l//st[b])%size[b] for b in range(m)]
            for t in range(images+1):
                if t==0: o=l
                else:
                    pv=list(range(m))
                    for g in groups.values():
                        h=g[:]; rnd.shuffle(h)
                        for a,b in zip(g,h): pv[a]=b
                    h=list(range(k,m)); rnd.shuffle(h)
                    for a,b in zip(range(k,m),h): pv[a]=b
                    o=0
                    for b in range(m):
                        d=ds[b]
                        if b>=k and rnd.random()<.5: d=size[b]-1-d
                        o=o+d*st[pv[b]]
                c=(La[o]+1).tolist(); S.add_clause([-c[0],-c[1]]+c[2:]); cuts+=1
        if not quiet and it%100==0: print(it,cuts,round(time.time()-t0),"solve",round(tsolve),flush=True)
    print("UNSAT",k,z,ones,"free",free,it,cuts,round(time.time()-t0,1),flush=True)
if __name__=="__main__": run(*map(int,sys.argv[1:]))
