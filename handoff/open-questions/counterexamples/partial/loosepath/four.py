# end to end check of the four mover zero trim solution set from the definition of the tests
from fractions import Fraction as F
from itertools import combinations, product
import random, sys, time
from tables import faces, det, records, EX
P3=((0,1),(0,2),(1,2))
def dirs(groups,rng,q):
    u={}
    for i,g in enumerate(groups):
        for f in g:
            r=[F(rng.randrange(1,q),q) for _ in range(3)]; r[i]=F(1); u[f]=tuple(r)
    return u
def cross(l1,l2):
    # barycentric point on tau_i = z(tau_i+tau_j) for two pairs
    (p,z1),(q,z2)=l1,l2
    sh=(set(p)&set(q)).pop(); t=[None]*3; t[sh]=F(1)
    for (i,j),z in(l1,l2):
        if i==sh: t[j]=(1-z)/z
        else: t[i]=z/(1-z)
    S=sum(t); return tuple(x/S for x in t)
def cut(poly,line):
    (i,j),z=line
    f=[(1-z)*p[i]-z*p[j] for p in poly]
    if max(f)<=0 or min(f)>=0: return [poly]
    A=[];B=[];n=len(poly)
    for k in range(n):
        p,a=poly[k],f[k]; r,b=poly[(k+1)%n],f[(k+1)%n]
        if a>=0:A.append(p)
        if a<=0:B.append(p)
        if a*b<0:
            t=a/(a-b); m=tuple(x+(y-x)*t for x,y in zip(p,r)); A.append(m);B.append(m)
    return [A,B]
def build(groups,u):
    rec={p:records(groups,u,*p) for p in P3}
    A={p:{r[4] for r in rec[p]} for p in P3}; R={p:{r[5] for r in rec[p]} for p in P3}
    if any(A[p]&R[p] for p in P3): return None
    o=lambda z:z/(1-z)
    r13={o(z) for z in A[0,2]|R[0,2]}
    if any(o(a)*o(b) in r13 for a in A[0,1]|R[0,1] for b in A[1,2]|R[1,2]): return None
    half=lambda L:min(L)/2
    e={}
    M=[r[6] for r in rec[0,1]]
    e[0,1]=half([F(1)]+M)
    H=2*max([F(1)]+M)/e[0,1]
    a13=[(1,)]
    c=[F(1)]+[r[6] for r in rec[0,2]]
    for r in rec[0,2]:
        for a in A[0,1]:
            t=cross(((0,2),r[4]),((0,1),a)); c.append(r[6]*(t[0]+t[2])/H)
    e[0,2]=half(c)
    c=[F(1)]+[r[6] for r in rec[1,2]]
    top=max(H,1/e[0,2])
    for r in rec[1,2]:
        for p in((0,1),(0,2)):
            for z in A[p]|R[p]:
                t=cross(((1,2),r[4]),(p,z)); c.append(r[6]*(t[1]+t[2])/top)
    e[1,2]=half(c)
    lines=[(p,z) for p in P3 for z in sorted(A[p]|R[p])]
    polys=[[tuple(F(int(i==k)) for i in range(3)) for k in range(3)]]
    for l in lines: polys=[q for p in polys for q in cut(p,l)]
    def h(t):
        z=[k for k in range(3) if t[k]==0]
        if len(z)==2: return F(1)
        if len(z)==1:
            p=tuple(k for k in range(3) if t[k]!=0); r=t[p[0]]
            if r in R[p]: return 1/e[p]
            assert r in A[p]; return F(1)
        v=H
        for p in P3:
            if t[p[0]]/(t[p[0]]+t[p[1]]) in R[p]: v=max(v,1/e[p])
        return v
    tris=[]
    for q in polys:
        q=[x for i,x in enumerate(q) if x!=q[i-1]]
        for k in range(1,len(q)-1): tris.append((q[0],q[k],q[k+1]))
    return rec,A,R,e,tris,h,lines
class Mech:
    def __init__(s,groups,u,b):
        s.g,s.u=groups,u; s.rec,s.A,s.R,s.e,s.tris,s.h,s.lines=b
        H={p:s.h(p) for t in s.tris for p in t}; s.H=H
        # scaled surface triangles
        s.S=[tuple(tuple(x/H[p] for x in p) for p in t) for t in s.tris]
        # radial function of D_ij: list of projected edges by sector
        s.cache={}
    def height(s,t):
        if t in s.H: return s.H[t]
        if not hasattr(s,'np'):
            import numpy as np
            s.np=np; s.inv=np.linalg.inv(np.array([[[float(x) for x in p] for p in T] for T in s.tris]).transpose(0,2,1))
        co=s.inv@s.np.array([float(x) for x in t])
        for ix in s.np.nonzero(co.min(1)>-1e-6)[0]:
            T=s.tris[ix]
            d=det(*T)
            c=(det(t,T[1],T[2])/d,det(T[0],t,T[2])/d,det(T[0],T[1],t)/d)
            if min(c)>=0: return sum(a*s.H[p] for a,p in zip(c,T))
        raise ValueError
    def maxmass(s,p,z):
        """largest first+second mass in D_p on the ray of fraction z, from the projected triangles alone"""
        if (p,z) in s.cache: return s.cache[p,z]
        i,j=p; best=F(0)
        if not hasattr(s,'fS'):
            import numpy as np
            s.fS=np.array([[[float(x) for x in q] for q in T] for T in s.tris])
        fz=float(z); g=(1-fz)*s.fS[:,:,i]-fz*s.fS[:,:,j]
        for ix in ((g.max(1)>=-1e-9)&(g.min(1)<=1e-9)).nonzero()[0]:
            T=s.S[ix]
            f=[(1-z)*q[i]-z*q[j] for q in T]
            if max(f)<0 or min(f)>0: continue
            for a in range(3):
                if f[a]==0: best=max(best,T[a][i]+T[a][j])
                b=(a+1)%3
                if f[a]*f[b]<0:
                    t=f[a]/(f[a]-f[b]); best=max(best,sum(T[a][k]+(T[b][k]-T[a][k])*t for k in p))
        s.cache[p,z]=best; return best
    def passes(s,p,v,w,ti,tj):
        """displacement ti u_v - tj u_w in the allowed union, all triangles tried"""
        u=s.u; d=tuple(ti*x-tj*y for x,y in zip(u[v],u[w]))
        for c in s.g[p[0]]+s.g[p[1]]:            # single colour segments
            sg=1 if c in s.g[p[0]] else -1; q=u[c]
            if d[0]*q[1]==d[1]*q[0] and d[0]*q[2]==d[2]*q[0] and d[1]*q[2]==d[2]*q[1]:
                l=sg*d[0]/q[0]
                if 0<=l<=1: return True
        for a in s.g[p[0]]:
            for b in s.g[p[1]]:
                if not set(a)<set(b): continue
                A,B=u[a],u[b]
                if det(d,A,B)!=0: continue
                n=(A[1]*B[2]-A[2]*B[1],A[2]*B[0]-A[0]*B[2],A[0]*B[1]-A[1]*B[0])
                k=next(k for k in range(3) if n[k]!=0); i,j=(k+1)%3,(k+2)%3
                x=(d[i]*B[j]-d[j]*B[i])/n[k]; y=-(A[i]*d[j]-A[j]*d[i])/n[k]
                if x>=0 and y>=0 and (x+y==0 or x+y<=s.maxmass(p,x/(x+y))): return True
        return False
    def legal(s,t,L):
        h=s.height(t); m=[x/h for x in t]
        return all(s.passes(p,L[p[0]],L[p[1]],m[p[0]],m[p[1]]) for p in P3 if m[p[0]]>0 and m[p[1]]>0)
def chain(L,t):
    return all(set(L[i])<set(L[j]) for i,j in P3 if t[i]>0 and t[j]>0)
def check(fs,rng,q,nrand=40,maxlab=40):
    g=faces(fs)
    while True:
        u=dirs(g,rng,q)
        try: b=build(g,u)
        except AssertionError: b=None
        if b: break
    M=Mech(g,u,b); st=dict(legal=0,extra=0,illegal=0,arms=0)
    # vertices of every actual line in order, and midpoints between them
    gg=[x or [None] for x in g]
    Ls=list(product(*gg)); rng.shuffle(Ls)
    def ok(t,L):
        return all(t[i]==0 or L[i] is not None for i in range(3))
    for p in P3:
        k=3-p[0]-p[1]
        for z in sorted(M.A[p]):
            pts=sorted({t for T in M.tris for t in T if t[p[0]]*(1-z)==z*t[p[1]] and t[p[0]]+t[p[1]]>0},key=lambda t:t[p[0]]+t[p[1]])
            corner=tuple(F(int(i==k)) for i in range(3)); seq=[corner]+pts
            full=[]
            for a,c in zip(seq,seq[1:]): full+= [tuple((3-i)*x/3+i*y/3 for x,y in zip(a,c)) for i in(0,1,2)]
            full.append(seq[-1]); full=full[1:]
            labs={(r[0],r[1]) for r in M.rec[p] if r[4]==z}
            for v,w in labs:
                for c in gg[k]:
                    L=[None]*3; L[p[0]],L[p[1]],L[k]=v,w,c
                    good=[t for t in full if ok(t,L) and M.legal(t,L)]
                    pos=[full.index(t) for t in good]
                    if pos:
                        assert pos==list(range(len(pos))), ('not initial interval',fs,p,z,L,pos)
                        nb=all(set(x)<set(y) or set(y)<set(x) for x,y in((c,v),(c,w)))
                        assert nb; st['arms']+=1
                    st['extra']+=len(good); st['illegal']+=len(full)-len(good)
    # crossings of two actual lines with every label triple, random points too
    cr=[t for T in M.tris for t in T]+[tuple(x/3 for x in map(sum,zip(*T))) for T in M.tris]
    cr=list(set(cr)); rng.shuffle(cr)
    for t in cr[:nrand]:
        for L in Ls[:maxlab]:
            if not ok(t,L): continue
            l=M.legal(t,L); c=chain(L,t)
            if c: assert l,('registered pose rejected',t,L); st['legal']+=1
            elif l:
                bad=[p for p in P3 if t[p[0]]>0 and t[p[1]]>0 and not set(L[p[0]])<set(L[p[1]])]
                assert len(bad)==1,('two bad pairs pass',t,L)
                p=bad[0]; assert p!=(0,2) and t[p[0]]/(t[p[0]]+t[p[1]]) in M.A[p]
                st['extra']+=1
            else: st['illegal']+=1
    st['records']=tuple(len(M.rec[p]) for p in P3); st['triangles']=len(M.tris); st['eps']=min(map(float,M.e.values()))
    return st
if __name__=='__main__':
    rng=random.Random(1); T0=time.time(); lim=float(sys.argv[1]) if len(sys.argv)>1 else 240
    small={'one vertex':[(0,)],'two vertices':[(0,),(1,)],'edge':[(0,1)],'edge+vertex':[(0,1),(2,)],'two edges':[(0,1),(2,3)],'circle':[(0,1),(1,2),(0,2)],
      'triangle':[(0,1,2)],'triangle+vertex':[(0,1,2),(3,)],'triangle+tail':[(0,1,2),(2,3)],'triangle+edge':[(0,1,2),(3,4)]}
    tot={}
    k=0
    while time.time()-T0<lim*.6:
        n=list(small)[k%len(small)]; k+=1
        r=check(small[n],rng,rng.choice([13,101,1009]) if len(small[n])<2 else 1009)
        t=tot.setdefault(n,dict(runs=0,arms=0,legal=0,extra=0,illegal=0,rec=(0,0,0))); t['runs']+=1
        for c in('arms','legal','extra','illegal'): t[c]+=r[c]
        t['rec']=tuple(map(max,t['rec'],r['records']))
    for n,t in tot.items(): print(n,t,flush=True)
    for n,fs in {'two triangles':[(0,1,2),(0,2,3)],'two triangles at a point':[(0,1,2),(2,3,4)]}.items():
        if time.time()-T0<lim: print(n,check(fs,rng,1009,25,12),round(time.time()-T0),flush=True)
