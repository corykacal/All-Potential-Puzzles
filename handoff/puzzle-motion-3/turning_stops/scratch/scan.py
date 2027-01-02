import sys,random; sys.path.insert(0,'/home/user/swarm/turning_stops/lab')
from turning_stops import *
from math import *
random.seed(5)
def centre(alpha,A,B):
    # a1=z, a2=(sin a,0,cos a); upper = +y ; angle A at a1 from direction of a2, B at a2 from direction of a1
    n1=(-sin(A),cos(A),0)  # normal of great circle through a1 at azimuth A
    a2=(sin(alpha),0,cos(alpha)); e=(-cos(alpha),0,sin(alpha)) # towards a1
    d=tuple(cos(B)*e[i]+sin(B)*(0,1,0)[i] for i in range(3))
    n2=cross(a2,d)
    c=unit(cross(n1,n2))
    return c if c[1]>0 else tuple(-x for x in c)
bad=0;stat={}
for _ in range(600):
    n,m=random.randint(2,7),random.randint(2,7)
    al=random.uniform(.3,2.8)
    h1,h2=random.uniform(0.02,.98),random.uniform(0.02,.98)
    if cos(al)>=min(h1,h2)-1e-3: continue
    L=two_caps
    r1,r2=acos(h1),acos(h2)
    if r1+r2<=al+1e-3: continue
    def hw(al,r1,r2):
        # max half width
        best=0
        t=None
        ca=cos(al)/cos(r2)
        s=r1
        if abs(ca)<1:
            tt=acos(ca)
            if tt<r1: s=tt
        x=(cos(r2)-cos(al)*cos(s))/(sin(al)*sin(s))
        return acos(max(-1,min(1,x)))
    w1,w2=hw(al,r1,r2),hw(al,r2,r1)
    inrange=w1<=2*pi/n and w2<=2*pi/m
    c=centre(al,pi/n,pi/m)
    inL=c[2]>h1 and dot(c,(sin(al),0,cos(al)))>h2
    K=two_caps(al,h1,h2,n,m,300)
    anyc=any((lambda c:c[2]>h1 and dot(c,(sin(al),0,cos(al)))>h2)(centre(al,i*pi/n,j*pi/m)) for i in range(1,n) for j in range(1,m))
    key=(inrange,inL,anyc,K.finite); stat[key]=stat.get(key,0)+1
    if inrange and inL==K.finite: print('BAD',n,m,al,h1,h2,inL,K.finite,len(K.circles)); bad+=1
    if not inrange and anyc==K.finite: print('beyond',n,m,round(al,3),round(h1,3),round(h2,3),round(w1*n/pi,2),round(w2*m/pi,2),anyc,K.finite,len(K.circles))
print(bad,stat)
