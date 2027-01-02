import math
from e1 import E,deg,rad,pi
from law import g,m_,r_
def T(k,e):
    m=m_(k,e);r=r_(k,e);t=m-math.acos(k/2)
    pts=[t+1e-7+(r-t)*i/300 for i in range(301)]
    return min((a+g(k,e,a),a) for a in pts)
def H(k,e,s,na=60,nb=60):
    "largest b>=0 such that disc 1 with bites 0 and s may cross with disc 2 (one bite) fixed b off"
    def ok(b): return all(E(k,[s*i/na,s*i/na-s],[b])<=e for i in range(na+1))
    best=None
    for j in range(nb+1):
        b=(s/2+ (0))*0+ j*1.2*s/nb
        if ok(b): best=b
    return best
for k in(1.2,1.42,1.6,1.8125,1.95):
    for e in(0.0001,.01,.0286,.05,.1):
        m=m_(k,e);r=r_(k,e);t=m-math.acos(k/2);T0,a0=T(k,e)
        out=[]
        for f in(1.001,1.05,1.1,1.2,1.3,1.5):
            s=T0*f; h=H(k,e,s); out.append("s%.1f:H%.1f(%.2f)"%(deg(s),deg(h),h/s))
        print(k,e,"T%.1f m%.1f r%.1f t%.1f slot%.1f"%tuple(map(deg,(T0,m,r,t,2*r))),*out)
