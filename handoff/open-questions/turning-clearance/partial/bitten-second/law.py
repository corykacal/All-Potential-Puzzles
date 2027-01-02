import math,random,sys
from e1 import E,ringe,deg,pi
def g(k,e,a):
    "largest b with (a,b) free, one bite each, same turning sense"
    lo,hi=0.,pi
    if E(k,[a],[0])>e: return -1
    # free set in b is an interval from 0 ? scan then bisect
    b=0;st=.01
    while b<pi and E(k,[a],[b+st])<=e: b+=st
    lo,hi=b,b+st
    for _ in range(25):
        m=(lo+hi)/2
        if E(k,[a],[m])<=e: lo=m
        else: hi=m
    return lo
def m_(k,e): return math.acos((1+k*k-(1+e)**2)/(2*k))
def r_(k,e): return 2*math.asin(math.sqrt(((1+e)**2-1)/(4*k*(k-1))))
if __name__=="__main__":
    for k in(1.2,1.42,1.6,1.8125,1.95):
        for e in(0.0001,.01,.03,.1,.2):
            if 1+k*k-(1+e)**2<0: continue
            m=m_(k,e);r=r_(k,e);t=m-math.acos(k/2);best=(9,0);mono=True;pg=9
            pts=[t+1e-7+(r-t)*i/60 for i in range(61)]+[r+(m-r)*i/40 for i in range(41)]
            for a in pts:
                v=g(k,e,a)
                if v>pg+1e-3: mono=False
                pg=v; best=min(best,(a+v,a))
            print(k,e,"t %.1f r %.1f m %.1f  T %.2f at a=%.1f  m+r %.2f  g(r) %.2f mono %s"%(deg(t),deg(r),deg(m),deg(best[0]),deg(best[1]),deg(m+r),deg(g(k,e,r)),mono))
