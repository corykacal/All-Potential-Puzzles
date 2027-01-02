"""Exploratory. Bills of two planar devices on laps, and the largest mean of P-Q over all routes on a grid of price vectors.
Serves research/travel/rotation_carrier.md, Lemma 3. Needs numpy and scipy. Floating point, no certificate."""
import numpy as np
# boundary of square [-1,1]^2 as grid of 4N points
def grid(N):
    t=-1+2*np.arange(N)/N
    return np.concatenate([np.stack([np.ones(N),t],1),np.stack([-t,np.ones(N)],1),np.stack([-np.ones(N),-t],1),np.stack([t,-np.ones(N)],1)])
class Fam:
    """letters 0..k-1; P: list of vertex arrays (2d), Q: list of [lo,hi]"""
    def __init__(s,P,Q,N=32,good=None):
        s.k=len(P); s.P=[np.array(v,float) for v in P]; s.Q=np.array(Q,float); s.g=grid(N)
        g=s.g; U=g[:,None,:]-g[None,:,:]
        s.S=[np.min(U@v.T,axis=2) for v in s.P]
        s.good=good or set()
    def f(s,X,Y,Z):
        lo,hi=s.Q[Y]; c=s.Q.mean(1)
        a=c[X]>c[Y]; b=c[Z]>c[Y]
        return -2*hi if a and b else 2*lo if (not a and not b) else 0.
    def top(s,D,eps,T=60,tol=1e-9):
        """value iteration: return sup mean estimate bounds of gain-D+eps*bad"""
        k=s.k; n=len(s.g)
        V={(X,Y):np.zeros(n) for X in range(k) for Y in range(k) if X!=Y}
        hist=[]
        for t in range(T):
            W={}
            for Y in range(k):
                M={X:(V[X,Y][:,None]+s.S[Y]).max(0) for X in range(k) if X!=Y}
                for Z in range(k):
                    if Z==Y: continue
                    W[Y,Z]=np.max([M[X]-s.f(X,Y,Z)-D+(0 if (X,Y,Z) in s.good else eps) for X in M],axis=0)
            d=[W[q]-V[q] for q in W]
            hi=max(x.max() for x in d); lo=min(x.min() for x in d)
            V=W; hist.append(max(x.max() for x in V.values()))
            if hi-lo<tol: break
        return lo,hi,hist
def goodset(loops,names):
    g=set()
    for a in loops:
        for b in loops:
            w=a+b
            for i in range(len(w)):
                t=tuple(names.index(w[(i+j)%len(w)]) for j in range(3))
                g.add(t); g.add(t[::-1])
    return g
# laps
from scipy.optimize import linprog
import itertools
def lapP(P,w):
    """min cyclic L1 travel by LP, P list of vertex arrays"""
    n=len(w); d=P[0].shape[1]; idx=[];st=0
    for a in w: idx.append((st,len(P[a]))); st+=len(P[a])
    nv=st+n*d; c=np.zeros(nv); c[st:]=1
    A=[];b=[]
    for i in range(n):
        j=(i+1)%n
        for q in range(d):
            for sg in (1,-1):
                r=np.zeros(nv); r[idx[j][0]:idx[j][0]+idx[j][1]]+=sg*P[w[j]][:,q]; r[idx[i][0]:idx[i][0]+idx[i][1]]-=sg*P[w[i]][:,q]; r[st+i*d+q]=-1
                A.append(r); b.append(0)
    Ae=np.zeros((n,nv))
    for i in range(n): Ae[i,idx[i][0]:idx[i][0]+idx[i][1]]=1
    R=linprog(c,A_ub=np.array(A),b_ub=b,A_eq=Ae,b_eq=np.ones(n),method='highs')
    return R.fun
def lapQ1(Q,w):
    n=len(w); c=Q.mean(1); s=0
    for i in range(n):
        X,Y,Z=w[i-1],w[i],w[(i+1)%n]
        if c[X]>c[Y] and c[Z]>c[Y]: s-=2*Q[Y][1]
        elif c[X]<c[Y] and c[Z]<c[Y]: s+=2*Q[Y][0]
    return s
def laps(k,n):
    for w in itertools.product(range(k),repeat=n):
        if w[0]!=min(w): continue
        if all(a!=b for a,b in zip(w,w[1:]+w[:1])):
            r=[w[i:]+w[:i] for i in range(n)]
            if w==min(r+[t[::-1] for t in r]): yield w
