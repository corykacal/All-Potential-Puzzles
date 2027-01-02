import numpy as np
from scipy.optimize import linprog
from scipy.spatial import HalfspaceIntersection
K=12; SC=30.0
def gens(n,mu):
    n=np.asarray(n,float); n/=np.linalg.norm(n); a=np.array([1,0,0]) if abs(n[0])<.8 else np.array([0,1,0]); t1=np.cross(n,a); t1/=np.linalg.norm(t1); t2=np.cross(n,t1)
    o=mu/np.cos(np.pi/K); return [n+o*(np.cos(2*np.pi*k/K)*t1+np.sin(2*np.pi*k/K)*t2) for k in range(K)]
def holds(P,N,mu,p,F):
    """can contacts at P with inward normals N and friction mu balance the push F at p, of any size?"""
    A=[];
    for q,n in zip(P,N):
        for g in gens(n,mu): A.append(np.r_[g,np.cross(q,g)/SC])
    A=np.array(A).T; b=-np.r_[F,np.cross(p,F)/SC]
    r=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=b,bounds=(0,None),method="highs"); return r.status==0
def vertices(C,dof):
    """C: list of (point, inward normal, gap). dof: columns of (dx,dy,dz,rx,ry,rz) that are limited. returns unique active sets"""
    P=np.array([c[0] for c in C],float); N=np.array([c[1] for c in C],float); g=np.array([c[2] for c in C],float)
    J=np.hstack([N,np.cross(P,N)/SC])[:,dof]      # gap change = n.(d + r x p) = n.d + r.(p x n)
    H=np.hstack([-J,-g[:,None]]); V=HalfspaceIntersection(H,np.zeros(len(dof)),qhull_options="QJ").intersections
    S={}
    for v in V:
        gap=g+J@v
        if gap.min()<-1e-3 or not np.isfinite(v).all(): continue
        S.setdefault(tuple(np.flatnonzero(gap<2e-3)),v)
    return P,N,S
def worst(P,N,S,pushes,hi=6.0,tol=5e-3):
    """smallest friction at which any contact set can hold any of the pushes"""
    best,arg=hi,None
    sets=[s for s in S if not any(set(s)<set(t) for t in S)]
    for lab,p,F in pushes:
        F=np.array(F,float)/np.linalg.norm(F); p=np.array(p,float)
        for s in sets:
            i=list(s)
            if not holds(P[i],N[i],best-tol,p,F): continue
            lo,h=0.0,best-tol
            while h-lo>tol: m=(lo+h)/2; lo,h=(lo,m) if holds(P[i],N[i],m,p,F) else (m,h)
            best,arg=h,(lab,s)
    return best,arg,len(sets)
