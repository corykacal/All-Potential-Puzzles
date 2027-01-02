import itertools, random
from collections import deque
def legal(sizes, faces):
    """faces[(i,j)] i<j: set of open pairs; missing = all open"""
    out=[()]
    for i,n in enumerate(sizes):
        fs=[(a,f) for (a,b),f in faces.items() if b==i]
        out=[p+(v,) for p in out for v in range(n) if all((p[a],v) in f for a,f in fs)]
    return set(out)
def cubes(P):
    """cells as (corner, tuple of directions), by dimension"""
    P=set(P); N=len(next(iter(P))) if P else 0
    dims=[[(p,()) for p in sorted(P)]]
    have=set(dims[0])
    while dims[-1]:
        new=[]
        for p,D in dims[-1]:
            for i in range((D[-1]+1) if D else 0,N):
                q=p[:i]+(p[i]+1,)+p[i+1:]
                if (q,D) in have: new.append((p,D+(i,)))
        have|=set(new); dims.append(new)
    return dims[:-1]
def rank(cols,m):
    piv={};r=0
    for c in cols:
        c=dict(c)
        while c:
            k=max(c)
            if k not in piv: 
                inv=pow(c[k],-1,m); piv[k]={i:v*inv%m for i,v in c.items()}; r+=1; break
            f=c[k]
            for i,v in piv[k].items():
                w=(c.get(i,0)-f*v)%m
                if w: c[i]=w
                else: c.pop(i,None)
    return r
def betti(P,m=2):
    if not P: return [0]
    d=cubes(P); rk=[0]
    for k in range(1,len(d)):
        cols=[]
        for p,D in d[k]:
            c={}
            for s,i in enumerate(D):
                E=D[:s]+D[s+1:]; q=p[:i]+(p[i]+1,)+p[i+1:]
                c[q,E]=(1 if s%2==0 else m-1)%m; c[p,E]=(m-1 if s%2==0 else 1)%m
            cols.append(c)
        rk.append(rank(cols,m))
    rk.append(0)
    b=[len(d[k])-rk[k]-rk[k+1] for k in range(len(d))]
    while len(b)>1 and b[-1]==0:b.pop()
    return b
def flood(closed,h,w,corner):
    S={c for c in closed if c[0] in(0,h-1) or c[1] in(0,w-1)}; st=list(S)
    while st:
        r,k=st.pop()
        for a in(-1,0,1):
            for b in(-1,0,1):
                if (a or b) and (corner or not(a and b)):
                    q=(r+a,k+b)
                    if q in closed and q not in S:S.add(q);st.append(q)
    return S
def loose(f,h,w,corner=False):
    cl={(r,k) for r in range(h) for k in range(w)}-set(f)
    return cl-flood(cl,h,w,corner)
