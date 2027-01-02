import sys,itertools,math,numpy as np,time
from arr import *
kind=sys.argv[1]; P=Prog(mirrors(kind)); n=len(P.F); m=len(P.E)
L=P.tot; 
fe=[[d//2 for d in c] for c in P.F]
adj=[set() for _ in range(n)]
for e in range(m):
    a,b=P.face[2*e],P.face[2*e+1]; adj[a].add(b);adj[b].add(a)
per=np.array([P.len[x].sum() for x in fe])
flux=lambda f,k:abs(P.area[f]-2*pi*k)
ex1=lambda f,k:math.hypot(per[f],flux(f,k))-per[f]
print(kind,n,"single excess",[round(ex1(0,k),2) for k in(-2,-1,1,2,3)])
# pair minimum
def best_pair():
    return min((P.solve(np.bincount([0,g],minlength=n)),g) for g in range(n))
T,g=best_pair(); X=(T-1)*L; print("target factor",T,"excess",X)
# local lower bound for a set with charges: only constraints at those faces; solve small convex problem by dual ascent on u_f (others u=0)
def local(S,ks):
    S=list(S); es=sorted({e for f in S for e in fe[f]}); idx={f:i for i,f in enumerate(S)}
    A=np.zeros((len(es),len(S)))
    for r,e in enumerate(es):
        a,b=P.face[2*e],P.face[2*e+1]
        if a in idx:A[r,idx[a]]+=1
        if b in idx:A[r,idx[b]]-=1
    l=P.len[es]; c=np.array([P.area[f]-2*pi*k for f,k in zip(S,ks)])
    # primal: min sum hypot(l,b) s.t. A^T b=c ; concave dual max u.c+sum l sqrt(1-(Au)^2)
    b0=np.linalg.lstsq(A.T,c,rcond=None)[0]; 
    u_,s_,vt=np.linalg.svd(A.T); Z=vt[np.linalg.matrix_rank(A):].T
    x=np.zeros(Z.shape[1]); fv=lambda x:np.hypot(l,b0+Z@x).sum(); f=fv(x)
    for it in range(60):
        z=b0+Z@x;h=np.hypot(l,z);gr=Z.T@(z/h);H=Z.T@((l*l/h**3)[:,None]*Z)+1e-12*np.eye(len(x))
        dx=-np.linalg.solve(H,gr);t=1
        while fv(x+t*dx)>f+1e-4*t*(gr@dx) and t>1e-8:t/=2
        x=x+t*dx;f2=fv(x)
        if f-f2<1e-10:break
        f=f2
    return fv(x)-l.sum()
# connected charged components up to symmetry-free enumeration with local excess < X
vals=[k for k in range(-6,7) if k and min(ex1(f,k) for f in range(n))<X]
t0=time.time()
# enumerate connected comps by growth: note adding constraint only increases local excess
comps={}; frontier={}
for f in range(n):
    for k in vals:
        e=ex1(f,k)
        if e<X: frontier[((f,k),)]=e
while frontier:
    comps.update(frontier); new={}
    for c,e in frontier.items():
        S={f for f,_ in c}; nb=set().union(*[adj[f] for f in S])-S
        for f in nb:
            for k in vals:
                c2=tuple(sorted(c+((f,k),)))
                if c2 in comps or c2 in new: continue
                e2=local([a for a,_ in c2],[b for _,b in c2])
                if e2<X: new[c2]=e2
    frontier=new; print("size",len(next(iter(new))) if new else 0,len(new),round(time.time()-t0,1),flush=True)
L_=sorted(comps.items(),key=lambda t:t[1]); print("components",len(comps))
mn=L_[0][1]; cnt=0; worst=(9,);tested=0;vals_=[]
from collections import Counter
C=Counter()
info=[(c,e,{f for f,_ in c},set().union(*[adj[f] for f,_ in c]),sum(k for _,k in c)) for c,e in L_]
def rec(i,cur,e,S,N,q):
    global tested,worst
    if q==2 and cur:
        k=np.zeros(n)
        for f,v in cur:k[f]=v
        v=P.solve(k);tested+=1;vals_.append(v)
        if v<worst[0]-1e-9: worst=(v,cur)
    for j in range(i,len(info)):
        c,e2,S2,N2,q2=info[j]
        if e+e2>=X:break
        if S2&S or S2&N: continue
        rec(j+1,cur+c,e+e2,S|S2,N|N2,q+q2)
# symmetry: require face 0-orbit? plain run
if len(sys.argv)>2:
    sys.exit()
rec(0,(),0,set(),set(),0)
vals_.sort(); print("tested",tested,"min",worst,"values",np.round(vals_[:1],6),[round(v,5) for v in sorted({round(v,6) for v in vals_})[:6]],round(time.time()-t0,1))
