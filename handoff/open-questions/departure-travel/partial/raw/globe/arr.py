import numpy as np, itertools, math
from math import pi
def arrangement(N):
    N=np.array([n/np.linalg.norm(n) for n in N],float); V=[];inc=[dict() for _ in N]
    def vid(p):
        for i,q in enumerate(V):
            if np.linalg.norm(p-q)<1e-7: return i
        V.append(p); return len(V)-1
    on=[set() for _ in N]
    for i,j in itertools.combinations(range(len(N)),2):
        p=np.cross(N[i],N[j]); p/=np.linalg.norm(p)
        for s in(1,-1):
            v=vid(s*p); on[i].add(v); on[j].add(v)
    E=[]; 
    for i,n in enumerate(N):
        a=np.cross(n,[.123,.456,.789]);a/=np.linalg.norm(a);b=np.cross(n,a)
        o=sorted(on[i],key=lambda v:math.atan2(V[v]@b,V[v]@a))
        for x,y in zip(o,o[1:]+o[:1]):
            E.append((x,y,math.acos(np.clip(V[x]@V[y],-1,1)),i))
    V=np.array(V)
    # darts: 2e (x->y),2e+1 (y->x); left faces
    out={}
    for e,(x,y,l,i) in enumerate(E):
        for d,(p,q) in ((2*e,(x,y)),(2*e+1,(y,x))):
            t=V[q]-V[p]*(V[p]@V[q]); 
            if np.linalg.norm(t)<1e-9: t=np.cross(N[i],V[p])*(1 if d%2==0 else -1)
            out.setdefault(p,[]).append((d,t/np.linalg.norm(t)))
    order={}
    for p,L in out.items():
        z=V[p];a=L[0][1];b=np.cross(z,a)
        L.sort(key=lambda s:math.atan2(s[1]@b,s[1]@a)); order[p]=[d for d,_ in L]
    head=lambda d:E[d//2][1] if d%2==0 else E[d//2][0]
    nxt={}
    for d in range(2*len(E)):
        q=head(d); o=order[q]; k=o.index(d^1); nxt[d]=o[(k-1)%len(o)]  # clockwise next from reverse => left face
    face=-np.ones(2*len(E),int);F=[]
    for d in range(2*len(E)):
        if face[d]<0:
            c=[];x=d
            while face[x]<0: face[x]=len(F);c.append(x);x=nxt[x]
            F.append(c)
    # areas
    area=[]
    for c in F:
        ang=0
        for d in c:
            e=nxt[d];q=head(d)
            t=dict(out[q]);a=t[e];b=t[d^1]
            th=math.atan2(np.cross(a,b)@V[q],a@b)%(2*pi); ang+=th
        area.append(ang-(len(c)-2)*pi)
    return V,E,F,face,np.array(area)
class Prog:
    def __init__(s,N,w=None):
        s.V,s.E,s.F,s.face,s.area=arrangement(N)
        m=len(s.E); s.len=np.array([e[2] for e in s.E]); s.w=np.ones(m) if w is None else w
        s.D=np.zeros((m,len(s.V)))
        for k,e in enumerate(s.E): s.D[k,e[0]]-=1; s.D[k,e[1]]+=1
        s.B=np.zeros((len(s.F),m))
        for f,c in enumerate(s.F):
            for d in c: s.B[f,d//2]+=1 if d%2==0 else -1
        s.Bp=np.linalg.pinv(s.B)
        assert abs(s.area.sum()-4*pi)<1e-6 and len(s.V)-m+len(s.F)==2
        s.tot=(s.w*s.len).sum()
    def solve(s,k,act=None,full=False):
        b=s.Bp@(s.area-2*pi*np.asarray(k)); x=np.zeros(len(s.V))
        fv=lambda x:(s.w*np.hypot(s.len,b+s.D@x)).sum()
        f=fv(x)
        for it in range(200):
            z=b+s.D@x; h=np.hypot(s.len,z); g=s.D.T@(s.w*z/h); H=s.D.T@((s.w*s.len**2/h**3)[:,None]*s.D)+1e-12*np.eye(len(x))
            dx=-np.linalg.lstsq(H,g,rcond=None)[0]; t=1
            while fv(x+t*dx)>f+1e-4*t*(g@dx) and t>1e-10: t/=2
            x=x+t*dx; f2=fv(x)
            if f-f2<1e-12*f: f=f2;break
            f=f2
        return (f/s.tot,b+s.D@x) if full else f/s.tot
phi=(1+5**.5)/2
def mirrors(kind):
    if kind=='oct3': return [(1,0,0),(0,1,0),(0,0,1)]
    if kind=='tet6': return [(1,s,0) for s in(1,-1)]+[(1,0,s) for s in(1,-1)]+[(0,1,s) for s in(1,-1)]
    if kind=='oct9': return mirrors('oct3')+mirrors('tet6')
    R=[]
    for s in itertools.product((1,-1),repeat=2):
        for c in range(3):
            v=[1,s[0]*phi,s[1]/phi]; v=v[-c:]+v[:-c]; R.append(tuple(v))
    if kind=='ico15': return mirrors('oct3')+R
    five=[(0,1,phi),(0,1,-phi),(1,phi,0),(1,-phi,0),(phi,0,1),(-phi,0,1)]
    if kind=='ico6': return five
    three=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]+[(0,1/phi,s*phi) for s in(1,-1)]+[(1/phi,s*phi,0) for s in(1,-1)]+[(s*phi,0,1/phi) for s in(1,-1)]
    if kind=='ico10': return three
    if kind=='tet4': return three[:4]
    if kind=='ico16': return five+three
    if kind=='ico21': return mirrors('ico15')+five
    if kind=='ico25': return mirrors('ico15')+three
    if kind=='ico31': return mirrors('ico15')+five+three
    if kind=='oct13': return mirrors('oct9')+three[:4]
    if kind=='oct7': return mirrors('oct3')+three[:4]
    if kind=='oct10': return mirrors('tet6')+three[:4]
if __name__=="__main__":
    for kind in 'oct3 tet4 tet6 ico6 oct7 oct9 oct10 ico10 oct13 ico15 ico16 ico21 ico25 ico31'.split():
        P=Prog(mirrors(kind)); n=len(P.F); best=(9,)
        cen=[sum(P.V[P.E[d//2][d%2]] for d in c) for c in P.F]; cen=np.array([c/np.linalg.norm(c) for c in cen])
        # classes of first face by sorted length/area key
        keys={}
        for f in range(n): keys.setdefault((len(P.F[f]),round(P.area[f],6)),f)
        for f in keys.values():
            for g in range(n):
                k=np.zeros(n);k[f]+=1;k[g]+=1
                v=P.solve(k)
                if v<best[0]: best=(v,f,g,math.degrees(math.acos(np.clip(cen[f]@cen[g],-1,1))))
        print(kind,len(P.V),len(P.E),n,best,flush=True)
