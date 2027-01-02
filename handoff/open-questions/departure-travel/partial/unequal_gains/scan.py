# Table of straight loop bound and best integer mixture for all small triples. Exploratory, floating point.
import numpy as np, itertools, math
from scipy.optimize import linprog
def go(v,n=3000):
    v=np.array(v);D=int(v@v);sd=math.sqrt(D)
    R=max(3,int(max(v))) ; R=min(R,8)
    A=[np.array(a) for a in itertools.product(range(-R,R+1),repeat=3) if np.dot(a,v)==1]
    A=sorted(A,key=lambda a:a@a)[:40];det=math.sqrt(D*(A[0]@A[0]))
    # straight loops: visible lattice points from integer x mod v ; shortest lift vs free
    best=(1,None)
    for x in itertools.product(range(-6,7),repeat=3):
        x=np.array(x)
        if not x.any() or math.gcd(*map(int,x))!=1: continue
        d=int(x@v); 
        if abs(d)*2>D: continue
        fr=int(x@x)-d*d/D
        if fr<1e-9: continue
        r=math.sqrt(int(x@x)/fr)
        if r>best[0]+1e-12: best=(r,tuple(map(int,x)))
    a0=A[0]-v/D
    e1=a0/np.linalg.norm(a0) if np.linalg.norm(a0)>1e-9 else None
    if e1 is None: return None
    e2=np.cross(v/sd,e1);th=np.linspace(0,np.pi,n,endpoint=False)
    x=np.array(best[1]);z=x-(x@v)/D*v; th=np.append(th,math.atan2(z@e2,z@e1)%np.pi)
    U=np.outer(np.cos(th),e1)+np.outer(np.sin(th),e2)
    C=np.sqrt(1+D*(U@np.array(A).T)**2);k=len(A)
    r=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[C,-np.ones(len(U))],b_ub=np.zeros(len(U)),A_eq=[np.r_[np.ones(k),0]],b_eq=[1],bounds=[(0,None)]*(k+1),method='highs')
    return D,det,best,r.fun,[(tuple(map(int,A[i])),round(r.x[i],3)) for i in range(k) if r.x[i]>1e-4]
if __name__=='__main__':
    for v in itertools.combinations_with_replacement(range(1,8),3):
        if math.gcd(*v)!=1: continue
        g=go(v)
        if g is None: continue
        D,det,b,lp,sup=g
        tag='DET' if lp>det-1e-4 else ('LOOP' if lp<b[0]+2e-4 else 'GAP')
        print(v,D,round(det,4),'loop',round(b[0],4),b[1],'lp',round(lp,4),tag,len(sup) if tag!='LOOP' else sup)
