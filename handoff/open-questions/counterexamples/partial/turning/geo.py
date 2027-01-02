import numpy as np, itertools
from functools import lru_cache
# ---------- cells from PlatesOnRods.lean
class PR:
    """rules: list of lists of (plate index, bool)."""
    def __init__(s, N, F):
        s.N=N; s.M=len(F); s.F=F
    def ch(s,r,k):
        c=s.F[r]; c3=c+c+c
        return c3[k] if k<len(c3) else None
    def stop(s,r,k,i):
        if not 0<=r<s.M: return False
        l=s.ch(r,k); return l is not None and l[0]==i
    def named(s,r,i): return any(s.stop(r,k,i) for k in range(3))
    def arm(s,r,y):
        c=s.F[r]
        if any((i,True) in c and (i,False) in c for i,_ in c): return False
        return any(y==3*i+(1 if b else 2) for i,b in c)
    def window(s,x,z): return 0<=x<8*s.M and 2<=x%8<=3 and 0<=z<=1
    def hollow(s,x,y,z):
        N,M=s.N,s.M
        return ((0<=y<3*N and y%3!=0 and -1-y//3<=x<=8*M and -1<=z<=3+N-y//3) or
          (0<=y<=3*N and y%3==0 and s.window(x,z)) or
          ((y==-1 or y==3*N+1) and 0<=x<8*M and 2<=x%8<=5 and 0<=z<=1) or
          (y<=-2 and -1-x//8<=y and s.window(x,z)) or
          (3*N+2<=y<=3*N+M-x//8 and s.window(x,z)))
    def rod(s,r):
        N,M=s.N,s.M; C=set()
        for y in range(-1-r,3*N+M-r+1): C.add((8*r+2,y,0))
        for y in (-1,3*N+1):
            for x in (3,4): C.add((8*r+x,y,0))
        for y in range(0,3*N):
            if s.arm(r,y):
                for x in (0,1,3,4): C.add((8*r+x,y,0))
        if not s.F[r]:
            for x in (5,6): C.add((8*r+x,-1,0))
        return C
    def plate(s,i):
        N,M=s.N,s.M; C=set(); y=3*i+1
        for x in range(-1-i,8*M+1):
            for z in range(-1,3+N-i+1):
                r=x//8; m=x%8
                if (x<0 or x==8*M or z==-1 or z>=2 or m>=6 or ((m<=1 or m>=4) and not s.named(r,i)) or
                    (m==0 and z==0 and s.stop(r,0,i)) or (m==5 and z==0 and s.stop(r,1,i)) or
                    (m in(0,5) and z==1 and s.stop(r,2,i))): C.add((x,y,z))
        return C
    def parts(s): return [s.plate(i) for i in range(s.N)]+[s.rod(r) for r in range(s.M)]
    def bounds(s): return (-3-s.N,8*s.M+3),(-3-s.M,3*s.N+s.M+4),(-3,6+s.N)
    def outside(s):
        B=s.bounds()
        return {(x,y,z) for x in range(*B[0]) for y in range(*B[1]) for z in range(*B[2]) if not s.hollow(x,y,z)}
# ---------- cover a cell set by cuboids so that every block of at most 2x2x2 cells of the set lies in one of them
def cuboids(C):
    C=set(C); 
    blocks=[]
    for c in C:
        for d in itertools.product((0,1),repeat=3):
            b=[(c[0]+a,c[1]+e,c[2]+f) for a in range(d[0]+1) for e in range(d[1]+1) for f in range(d[2]+1)]
            if all(q in C for q in b): blocks.append((c,tuple(c[k]+d[k] for k in range(3))))
    blocks.sort(key=lambda b:-sum(b[1][k]-b[0][k] for k in range(3)))
    out=[]
    def full(lo,hi): return all((x,y,z) in C for x in range(lo[0],hi[0]+1) for y in range(lo[1],hi[1]+1) for z in range(lo[2],hi[2]+1))
    for lo,hi in blocks:
        if any(all(o[0][k]<=lo[k] and hi[k]<=o[1][k] for k in range(3)) for o in out): continue
        lo,hi=list(lo),list(hi); ch=True
        while ch:
            ch=False
            for k in (0,2,1):
                for sgn in (1,-1):
                    while True:
                        a,b=list(lo),list(hi)
                        if sgn==1: a[k]=b[k]=hi[k]+1
                        else: a[k]=b[k]=lo[k]-1
                        if full(a,b):
                            if sgn==1: hi[k]+=1
                            else: lo[k]-=1
                            ch=True
                        else: break
        out.append((tuple(lo),tuple(hi)))
    return out
class Body:
    """union of trimmed cuboids, centre = reference point"""
    def __init__(s,C,trim,ref=None):
        cb=cuboids(C); lo=np.array([c[0] for c in cb],float)+trim; hi=np.array([c[1] for c in cb],float)+1-trim
        s.ref=(lo.min(0)+hi.max(0))/2 if ref is None else np.array(ref,float)
        s.c=(lo+hi)/2-s.ref; s.h=(hi-lo)/2; s.n=len(cb)
        s.rad=float(np.max(np.linalg.norm(np.abs(s.c)+s.h,axis=1)))
def rotm(w):
    w=np.asarray(w,float); a=np.linalg.norm(w)
    K=np.array([[0,-w[2],w[1]],[w[2],0,-w[0]],[-w[1],w[0],0]])
    if a<1e-12: return np.eye(3)+K
    return np.eye(3)+np.sin(a)/a*K+(1-np.cos(a))/a**2*K@K
def sep(A,pA,RA,B,pB,RB):
    """largest separation over the 15 axes for the worst pair of cuboids. Positive value = lower bound of the distance."""
    cA=A.c@RA.T+A.ref+pA; cB=B.c@RB.T+B.ref+pB
    D=cB[None]-cA[:,None]                # nA nB 3
    axes=[RA[:,k] for k in range(3)]+[RB[:,k] for k in range(3)]
    for i in range(3):
        for j in range(3):
            v=np.cross(RA[:,i],RB[:,j]); n=np.linalg.norm(v)
            if n>1e-9: axes.append(v/n)
    L=np.array(axes)                      # m 3
    ra=A.h@np.abs(RA.T@L.T)              # nA m
    rb=B.h@np.abs(RB.T@L.T)
    s=np.abs(D@L.T)-ra[:,None]-rb[None]
    m=s.max(2); i=np.unravel_index(m.argmin(),m.shape)
    return m[i],i
class World:
    def __init__(s,box,g,trimwall=None):
        s.g=g; t=g/2; s.box=box
        s.b=[Body(C,t) for C in box.parts()]; s.w=Body(box.outside(),t if trimwall is None else trimwall,ref=(0,0,0))
        s.k=len(s.b)
    def clear(s,q,pairs=None,detail=False):
        """q: k x 6 (shift, rotation vector about the part's centre)"""
        R=[rotm(q[i,3:]) for i in range(s.k)]; best=(9,None); I=np.eye(3); z=np.zeros(3)
        for i in range(s.k):
            m,a=sep(s.b[i],q[i,:3],R[i],s.w,z,I)
            if m<best[0]: best=(m,(i,'w',a))
            for j in range(i):
                m,a=sep(s.b[i],q[i,:3],R[i],s.b[j],q[j,:3],R[j])
                if m<best[0]: best=(m,(i,j,a))
        return best if detail else best[0]
    def certify(s,a,b,depth=0,minstep=1e-5):
        """every pose on the straight segment from a to b is free. Returns (ok, smallest clearance seen, samples)."""
        # speed bound of every part over the whole segment, for a unit parameter
        v=np.array([np.linalg.norm(b[i,:3]-a[i,:3])+s.b[i].rad*np.linalg.norm(b[i,3:]-a[i,3:]) for i in range(s.k)])
        v2=np.sort(v)[::-1][:2].sum() if s.k>1 else v.max()
        t=0;low=9;n=0
        while True:
            c=s.clear(a+(b-a)*t); n+=1; low=min(low,c)
            if c<=0: return False,c,n,t
            if t>=1: return True,low,n,1
            dt=0.95*c/max(v2,1e-12)
            if dt<minstep: return False,c,n,t
            t=min(1,t+dt)
