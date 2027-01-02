"""python3 vis4.py k z ones images alive [seed]   places on N are free of contacts; legality variables created on demand"""
import sys,time,random,ctypes
from itertools import product,combinations
import numpy as np
from pysat.solvers import Solver
lib=ctypes.CDLL('raw/hidden_three/lazy.so'); lib.setc.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_uint64]
def run(k,z,ones=0,images=20,alive=0,seed=0,T=3,quiet=0,pre=None,incomp=1,maxbad=12,per=3,sym=1,solver='cadical153',off=None,hid=None,exits=1,maxtime=1e9,group=None):
    rnd=random.Random(seed); m=k+z; t0=time.time(); S=Solver(solver); n=[0]; tsolve=0
    off=off or [1]*ones+[2]*(k-ones); hid=hid or [T]*z; places=off+hid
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
            for a in range(places[b]-1): notsub(b,a,a+1); notsub(b,a+1,a)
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
            for a in range(places[c]):
                for i in range(k):
                    if i!=c: pose_exists([(c,a)],[(i,off[i])])
    if exits:
        for y in range(k):
            for zz in range(k):
                if zz!=y: pose_exists([(y,off[y]),(zz,off[zz]-1)],[(i,off[i]) for i in range(k) if i!=y])
    arr=lambda l:(ctypes.c_int*len(l))(*l)
    N=lib.init(m,k,arr(size),arr(off+[0]*z)); st=[1]*m; base=[sum(size[:b]) for b in range(m)]
    for b in range(m-2,-1,-1): st[b]=st[b+1]*size[b+1]
    pr=list(combinations(range(m),2))
    for p in product(*map(range,places)): S.add_clause([X[b,p[b],c,p[c]] for b,c in pr])
    L={}
    def leg(j):
        v=L.get(j)
        if v is None:
            v=L[j]=nv(); p=[j//st[b]%size[b] for b in range(m)]
            xs=[X[b,p[b],c,p[c]] for b,c in pr if p[b]<places[b] and p[c]<places[c]]
            for x in xs: S.add_clause([-v,-x])
            S.add_clause([v]+xs)
        return v
    Ys=sorted(range(1,1<<k),key=lambda y:(bin(y).count('1'),rnd.random())); YA=(ctypes.c_uint*len(Ys))(*Ys)
    cap=8000000; out=(ctypes.c_int*cap)(); it=cuts=0; ls=ctypes.c_int()
    if not quiet: print("built",round(time.time()-t0,1),flush=True)
    groups={}
    for b in range(k): groups.setdefault(off[b],[]).append(b)
    gl=list(groups.values()) if group is None else group
    bitpos={ (b,a):base[b]+a for b in range(m) for a in range(places[b])}
    while True:
        t1=time.time(); r=S.solve(); tsolve+=time.time()-t1
        if not r: break
        it+=1; M=S.get_model(); C={}
        for (b,a,c,e),v in X.items():
            if M[v-1]>0: C[b,a]=C.get((b,a),0)|1<<bitpos[c,e]
        for b in range(m):
            for a in range(size[b]): lib.setc(b,a,C.get((b,a),0))
        w=lib.cuts(YA,len(Ys),maxbad,per,cap,out,rnd.getrandbits(31),ctypes.byref(ls))
        if w<0: print("empty",-w); return
        if w==0:
            col=[key for key in X if M[X[key]-1]>0 and key[0]<key[2]]
            print("SAT",k,z,ones,it,cuts,round(time.time()-t0,1)); print(col,flush=True); return col
        i=0
        while i<w:
            nb=out[i+3]; l=out[i+1:i+3]+out[i+4:i+4+nb]; i+=4+nb
            l=np.array(l); ds=[(l//st[b])%size[b] for b in range(m)]
            for t in range((images if nb<600 else images//4)+1):
                if t==0: o=l
                else:
                    pv=list(range(m))
                    for g in gl:
                        h=g[:]; rnd.shuffle(h)
                        for a,b in zip(g,h): pv[a]=b
                    h=list(range(k,m)); rnd.shuffle(h)
                    if z>1 and len(set(hid))>1: h=list(range(k,m))
                    for a,b in zip(range(k,m),h): pv[a]=b
                    o=0
                    for b in range(m):
                        d=ds[b]
                        if b>=k and rnd.random()<.5: d=size[b]-1-d
                        o=o+d*st[pv[b]]
                c=[leg(j) for j in o.tolist()]; S.add_clause([-c[0],-c[1]]+c[2:]); cuts+=1
        if not quiet and it%50==0: print(it,cuts,len(L),"size",ls.value,round(time.time()-t0),"solve",round(tsolve),flush=True)
        if time.time()-t0>maxtime: print("TIMEOUT",k,z,ones,it); return None
    print("UNSAT",k,z,ones,it,cuts,round(time.time()-t0,1),flush=True); return False
if __name__=="__main__": run(*map(int,sys.argv[1:]))
