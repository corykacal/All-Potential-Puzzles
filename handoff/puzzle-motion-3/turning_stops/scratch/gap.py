import sys; sys.path.insert(0,'/home/user/swarm/turning_stops/lab')
from turning_stops import *
from math import *
def crit(n,m,lim=300):
    # equal depth h: bisect finite
    hF=max(0,min([cos(pi/k)/sqrt(1+cos(pi/k)**2) for k in (n,m)]))
    hJ=min(spin_centre_depths(n,m))
    row=[]
    for t in [i/12 for i in range(0,13)]:
        h=hJ+(hF-hJ)*t
        h+= 1e-4 if t==1 else (-1e-4 if t==0 else 0)
        c=two_caps(pi/2,h,h,n,m,lim)
        row.append((round(h,4), len(c.circles), c.pieces() if c.finite else None))
    return hJ,hF,row
for n,m in [(3,4),(3,5),(3,6),(5,6),(4,5),(4,6)]:
    print(n,m,*crit(n,m),sep='\n ')
for h in (.7,.5,.3,.1,.01): 
    c=two_caps(pi/2,h,h,4,4); print('44',h,c.finite,len(c.circles),c.pieces())
for h in (.7,.5,.3,.1,.01): 
    c=two_caps(pi/2,h,h,2,5); print('25',h,c.finite,len(c.circles),c.pieces())
