# Outward-rounded interval check of (4), independent of lab/frame_exact.py.
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING
L=Context(prec=34,rounding=ROUND_FLOOR); U=Context(prec=34,rounding=ROUND_CEILING)
class I:
    __slots__=("a","b")
    def __init__(s,a,b=None): s.a=D(a); s.b=D(a if b is None else b); assert s.a<=s.b
    def __add__(s,o): o=c(o); return I(L.add(s.a,o.a),U.add(s.b,o.b))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-c(o))
    def __rsub__(s,o): return c(o)-s
    def __mul__(s,o):
        o=c(o); P=[(x,y) for x in(s.a,s.b) for y in(o.a,o.b)]
        return I(min(L.multiply(*p) for p in P),max(U.multiply(*p) for p in P))
    __rmul__=__mul__
    def inv(s): assert s.a>0; return I(L.divide(D(1),s.b),U.divide(D(1),s.a))
    def __truediv__(s,o): return s*c(o).inv()
    def sqrt(s):
        e=D(10)**-33
        lo=L.sqrt(s.a); hi=U.sqrt(s.b)
        return I(L.subtract(lo,U.multiply(lo,e)) ,U.add(hi,U.multiply(hi,e)))
def c(x): return x if isinstance(x,I) else I(x)
PI=I("3.14159265358979323846264338327950","3.14159265358979323846264338327951")
def cs(x):
    cc=I(0);ss=I(0);t=I(1)
    N=60
    for n in range(N):
        sg=1 if n%4<2 else -1
        if n%2: ss=ss+sg*t
        else: cc=cc+sg*t
        t=t*x/I(n+1)
    r=max(abs(t.a),abs(t.b))*2
    return cc+I(-r,r),ss+I(-r,r)
def mean(x):
    co,s=cs(x)
    a,b=I(1),s; p=D("0.5"); loss=co*co*I(D("0.5"))
    for k in range(8):
        h=(a-b)*I(D("0.5")); a,b=(a+b)*I(D("0.5")),(a*b).sqrt(); p*=2
        loss=loss+I(p)*h*h
    # a>=M>=b ; tail sum_{n>8} 2^{n-1} c_n^2 with c_{n+1}<=c_n^2/(4b): below 1e-20 once c_8 tiny
    h=(a-b)*I(D("0.5")); hm=max(abs(h.a),abs(h.b)); assert hm<D("1e-14")
    loss=loss+I(0,D("1e-20"))
    lo=min(a.a,b.a); hi=max(a.b,b.b)
    return (I(1)-loss)/I(lo,hi)
def g(x):
    return I(2)*PI*(mean(x)-cs(x)[1])
def N(lo,n,only):
    top=D("1.57"); tot=D(0); w=(top-D(lo))/n; w=D(str(w))
    pts=[D(lo)+w*k for k in range(n)]+[top]
    G=[g(I(p)) for p in pts]; C=[cs(I(p))[0] for p in pts]
    for k in range(n):
        f=4*C[k+1]-2
        f=f.a
        v=L.multiply(f,G[k+1].a if f>=0 else G[k].b)
        if only: v=min(v,D(0))
        d=pts[k+1]-pts[k]
        tot=L.add(tot,L.multiply(v,d))
    # remaining [1.57, pi/2]: integrand >= -2 g(1.57)
    tail=U.multiply(D(2)*G[-1].b,D("0.0007963268"))
    return tot-tail
print("N(.86)>=",N("0.86",2000,False))
print("N(pi/3)>=",N("1.04",2000,True))
print("g(.02) in",g(I("0.02")).a,g(I("0.02")).b)
print("g(.85) in",g(I("0.85")).a,g(I("0.85")).b)
print("slack .02(g(.02)-g(.85)) >=",D("0.02")*(g(I("0.02")).a-g(I("0.85")).b))
