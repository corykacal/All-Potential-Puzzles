import sys,time; sys.path.insert(0,'/home/user/work/lantern/final/attack/escape')
from places import *
b=Board('/tmp/w_escape/stl/seed9_medium'); L=b.L
S=Scene(pieces(b,[0]*4,[0]*3))
be=hole(L,0,0); u=np.array([np.cos(np.radians(be)),np.sin(np.radians(be)),0]); v=np.array([-u[1],u[0],0])
# widest place in each horizontal slice within the hole/basket
g=np.arange(-1.5,1.51,0.05)
for z in np.arange(78,118,1.0):
    P=np.array([(16.4+a)*u+c*v+[0,0,z] for a in g for c in g]); d,n,q=S.near(P)
    k=d.argmax(); dd=q-P[k]
    # contacts near the best point
    res=[]
    for i in range(0,len(P),1):
        pass
    print(round(z,2),'best r',round(float(d[k]),3),'at dr,dt',(k//len(g))*0.05-1.5,(k%len(g))*0.05-1.5,n[k], 'at center', round(float(d[len(P)//2]),3))
