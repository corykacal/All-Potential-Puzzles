from math import *
def limit(P,lam,r,rho,e,h=None):
    k=P-lam-rho;q=rho+r-2*e
    def ok(D):
        ks=[(k,k)]
        if h: k2=min(k,P-sqrt((h+rho)**2-k*k)); ks+=[(k2,k),(k,k2)]
        return lam-r+2*e+D<P/2 and all(max(0,P/2+D-a)**2+max(0,P/2+D-b)**2<q*q for a,b in ks) and (not h or D<P/2-h+r-2*e)
    lo,hi=0,9
    for _ in range(60):
        m=(lo+hi)/2
        if ok(m):lo=m
        else:hi=m
    return lo
print([round(limit(9,3.5,2.7,1.8,e),3) for e in(0,.1,.2)],[round(2.38-1.41*e,3) for e in(0,.1,.2)],limit(9,3.5,2.7,1.8,0,5),limit(9,3.5,2.8,1.8,0,4.8))
# brute geometry: real wall = lane complement with corners rounded; distance test of the disc pin at the corner of the drift rectangle
import random
def wall(x,y,openp,lam,rho,h=None,P=9):
    """point in rounded wall round closed (0,0) : within rho of core minus home disc at (P,0)"""
    k=P-lam-rho;best=1e9
    N=120
    for i in range(N+1):
        for j in range(N+1):
            u=-k+2*k*i/N;v=-k+2*k*j/N
            if h and hypot(u-P,v)<h+rho: continue
            best=min(best,hypot(u-x,v-y))
    return best
for h,r in((None,2.7),(5,2.7),(4.8,2.8)):
    D=limit(9,3.5,r,1.8,0,h)
    for dd,name in((-.03,'below'),(.03,'above')):
        d=4.5+D+dd
        worst=max(wall(d*a/20,d*b/20,None,3.5,1.8,h) for a in range(-20,21) for b in range(-20,21) if abs(a)==20 or abs(b)==20)
        print(h,name,round(worst,3),'need below',1.8+r)
