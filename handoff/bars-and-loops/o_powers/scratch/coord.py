# search of coordinates (p,x,z): which small subgroups of SL2(p) are read at EVEN addresses, with period T (projective) and D(T)=-1
import sys
from math import gcd
def inv(a,p): return pow(a,-1,p)
def mulm(A,B,p): a,b,c,d=A; e,f,g,h=B; return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def powm(A,n,p):
    R=(1,0,0,1)
    while n:
        if n&1: R=mulm(R,A,p)
        A=mulm(A,A,p); n>>=1
    return R
def order(A,p):
    R=A;n=1
    while R!=(1,0,0,1): R=mulm(R,A,p);n+=1
    return n
def lcm(a,b): return a//gcd(a,b)*b
def proj(n): return n//2 if n%2==0 else n
def coords(p):
    ords={x:(order((0,p-1,1,x),p) if (x*x-4)%p else None) for x in range(p)}
    for x in range(p):
        for z in range(p):
            if ords[x] is None or ords[z] is None or x==z: continue
            n,m=ords[x],ords[z]
            pn,pm=proj(n),proj(m)
            T=lcm(pn,pm)*p
            sx=-1 if (n%2==0 and (T//pn)%2) else 1
            sz=-1 if (m%2==0 and (T//pm)%2) else 1
            if sx*sz!=-1: continue
            yield x,z,pn,pm,T
def hits(p,x,z,T):
    Z=(0,p-1,1,z); Y=(1,(x-z)%p,0,1); W=mulm(Y,Z,p); X=(W[3],-W[1]%p,-W[2]%p,W[0])
    X2,Y2,Z2=mulm(X,X,p),mulm(Y,Y,p),mulm(Z,Z,p)
    A=B=C=(1,0,0,1); d={}
    for s in range(T):
        g=mulm(mulm(A,B,p),C,p); d.setdefault(g,2*s)
        A,B,C=mulm(A,X2,p),mulm(B,Y2,p),mulm(C,Z2,p)
    return d
def neg(g,p): return tuple(-e%p for e in g)
def find(p,d,kind):
    """kind in C4,C8,Q8,Q16,C16: generators with all elements read at even addresses"""
    def ok(els): return all(e in d for e in els)
    one=(1,0,0,1)
    def cyc(g):
        r=[one];h=g
        while h!=one: r.append(h);h=mulm(h,g,p)
        return r
    if kind[0]=='C':
        k=int(kind[1:])
        for g in d:
            if neg(g,p) in d:
                c=cyc(g)
                if len(c)==k and ok(c): return (g,)
        return None
    k=int(kind[1:])//2
    tr0=[g for g in d if (g[0]+g[3])%p==0 and neg(g,p) in d]
    gens=[g for g in d if neg(g,p) in d and len(cyc(g))==k] if k>4 else tr0
    for g in gens:
        c=cyc(g)
        if not ok(c): continue
        gi=(g[3],-g[1]%p,-g[2]%p,g[0])
        for h in tr0:
            if mulm(mulm(h,g,p),(h[3],-h[1]%p,-h[2]%p,h[0]),p)==gi and ok([mulm(u,h,p) for u in c]): return (g,h)
    return None
def slots(p):
    e=p-1
    while e%2==0: e//=2
    return (p*p-1)//e
if __name__=="__main__":
    kind=sys.argv[1]; lo,hi=int(sys.argv[2]),int(sys.argv[3]); avoid=[int(c) for c in sys.argv[4].split(',')]
    res=[]
    for p in range(max(lo,5),hi):
        if any(p%q==0 for q in range(2,int(p**.5)+1)): continue
        if p in avoid: continue
        for x,z,pn,pm,T in coords(p):
            if any(T%q==0 for q in avoid): continue
            if T>400000: continue
            d=hits(p,x,z,T)
            r=find(p,d,kind)
            if r:
                print(kind,'p',p,'slots',slots(p),'x',x,'z',z,'orders',pn,pm,'T',T,r,[d[g] for g in r],flush=True); break
