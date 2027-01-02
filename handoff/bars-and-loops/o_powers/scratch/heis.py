"""Test: two swapped rows read the nonabelian group of order 27 and exponent 3.
Field K = F_729 = F_3[t]/(poly). Elements of L: (s1, s2; a, b, z) acting as the product unipotent * torus."""
import sys, itertools
# F_729 by log tables
P=3; E=6
def find():
    # primitive polynomial of degree 6 over F_3
    for c in itertools.product(range(3),repeat=6):
        if c[0]==0: continue
        v=(0,1,0,0,0,0); x=(1,0,0,0,0,0); n=0
        y=x
        while True:
            # multiply y by t
            top=y[5]; y=tuple(((y[i-1] if i else 0) - top*c[i])%3 for i in range(6)); n+=1
            if y==x: break
            if n>728: break
        if n==728: return c
c=find()
exp=[];y=(1,0,0,0,0,0)
for n in range(728):
    exp.append(sum(d*3**i for i,d in enumerate(y)))
    top=y[5]; y=tuple(((y[i-1] if i else 0)-top*c[i])%3 for i in range(6))
log={e:i for i,e in enumerate(exp)}
def add(a,b):
    r=0;m=1
    while a or b: r+=(a%3+b%3)%3*m; a//=3;b//=3;m*=3
    return r
ADD=[[0]*729 for _ in range(729)]
for a in range(729):
    for b in range(a,729):
        ADD[a][b]=ADD[b][a]=add(a,b)
NEG=[add(a,a) for a in range(729)]
def A(*xs):
    r=0
    for x in xs: r=ADD[r][x]
    return r
def M(*xs):
    l=0
    for x in xs:
        if x==0: return 0
        l+=log[x]
    return exp[l%728]
def I(x): return exp[-log[x]%728]
def S(a,b): return ADD[a][NEG[b]]
ONE=1
# group L: (p,q,a,b,z) = u*(torus), law (a,b,z)(a',b',z')=(a+a',b+b',z+z'+ab'), torus acts (pa,qb,pqz)
def mul(x,y):
    p,q,a,b,z=x; r,s,d,e,f=y
    d,e,f=M(p,d),M(q,e),M(p,q,f)
    return (M(p,r),M(q,s),A(a,d),A(b,e),A(z,f,M(a,e)))
E0=(1,1,0,0,0)
def inv(x):
    p,q,a,b,z=x
    u=(1,1,NEG[a],NEG[b],S(M(a,b),z))
    t=(I(p),I(q),0,0,0)
    return mul(t,u)
def pw(x,n):
    r=E0
    if n<0: x=inv(x);n=-n
    while n:
        if n&1: r=mul(r,x)
        x=mul(x,x);n>>=1
    return r
def conj(g,x): return mul(mul(g,x),inv(g))
w=exp[1]
mu=lambda n:{exp[728//n*i] for i in range(n)}
def good(n): return [m for m in range(1,729) if A(1,m) in mu(n) and S(1,m) in mu(n)]
print('order 13 steps',len(good(13)),'order 8 steps',len(good(8)))
m1=good(13)[0]; m2=good(8)[0]
g=exp[728//7]; a1=exp[728//13]; a2=exp[728//8]
best=None
for s1 in (1,2):
    for s2 in (0,1,2):
        G0=A(M(s1,m1,m2),s2)
        if G0==1: continue
        ta=tb=1
        wb=M(S(M(G0,S(g,1),I(g)),1),I(S(1,G0)))
        tau=(1,1,ta,tb,0)
        va=M(S(I(g),1),ta); vb=A(M(S(g,1),tb),M(g,wb))
        kap=M(s1,m1,m2,va,vb)
        gam=(g,I(g),0,0,0); kk=(1,1,0,0,kap)
        C=mul(gam,kk)
        assert mul(gam,kk)==mul(kk,gam)
        rho1=mul(tau,(1,1,0,wb,0))           # rho' : c B c^-1 = rho' beta rho'^-1
        al=(a1,a2,0,0,0)
        eta=(1,g,0,0,0)
        be=mul(inv(al),eta)
        AA=conj(tau,al)
        B1=conj(rho1,be); BB=conj(inv(C),B1)
        # rows: K free on a=X^2, b=Y X^-1, c=X Y ; here a=AA, c=C, b = B c^-1
        b=mul(BB,inv(C))
        # X: (1,h)->(2,h), (2,h)->(1,a h);  Y = b X
        # as elements of the wreath product: a pair of group elements and a swap
        def wm(x,y):   # x after y, x = (sw, x1, x2): point (i,h) -> (i^sw, x_i h)
            s,x1,x2=x; r,y1,y2=y
            if r==0: return (s, mul(x1,y1), mul(x2,y2))
            return (s^1, mul(x2,y1), mul(x1,y2))
        X=(1,E0,AA)              # row1 -> row2 by identity, row2 -> row1 by a
        def winv(x):
            s,x1,x2=x
            return (0,inv(x1),inv(x2)) if s==0 else (1,inv(x2),inv(x1))
        # Y = b X on row 1 frame: Y takes row 2 to row 1 by b*a ; row 1 to row 2 by c (since X Y = c on row 1, X: row2->row1 is a)
        Y=(1, mul(inv(AA),C), mul(b,AA))
        XY=wm(X,Y); assert XY[0]==0 and XY[1]==C
        Z=winv(XY)
        def wp(x,n):
            r=(0,E0,E0)
            while n:
                if n&1: r=wm(r,x)
                x=wm(x,x); n>>=1
            return r
        D=lambda t: wm(wm(wp(X,t),wp(Y,t)),wp(Z,t))
        # selected j
        L={a1:13}
        def dlog(base,n,val):
            return next(i for i in range(n) if exp[log[base]*i%728]==val)
        table={}
        for x in range(3):
            for y in range(3):
                i1=dlog(a1,13,A(1,M(x,m1))) ; i2=dlog(a2,8,A(1,M(y,m2)))
                for k in range(3):
                    j=next(j for j in range(2184) if j%13==i1 and j%8==i2 and j%7==0 and j%3==k)
                    table[x,y,k]=(2*j,D(2*j))
        vals={v for _,v in table.values()}
        closed=all(wm(u,v) in vals for u in vals for v in vals)
        nonab=any(wm(u,v)!=wm(v,u) for u in vals for v in vals)
        exp3=all(wm(wm(u,u),u)==(0,E0,E0) for u in vals)
        print(s1,s2,'distinct',len(vals),'closed',closed,'nonabelian',nonab,'exponent 3',exp3,'max length',max(t for t,_ in table.values()))
        if closed and len(vals)==27 and best is None: best=sorted(t for t,_ in table.values())
print(best)
