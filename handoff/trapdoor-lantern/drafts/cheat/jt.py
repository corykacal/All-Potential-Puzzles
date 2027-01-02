import sys,json,time,random; sys.path.insert(0,"/home/user/work/lantern/final/attack/motion")
from slop import *
def joint(A,B,pocket,top,ex,e,j=0,**k):
    sol=[0]*4; sol[A]=63; sol[B]=63
    L=dict(solid=sol,pocket=pocket,top=top,exit=ex,sites=[0,2,4]); lp=LP(L,[0]*4,[4 if q==j else 0 for q in range(3)],end=e,**k)
    lp.vertical(A,j,0,True); lp.vertical(B,j,1,False); x=lp.solve(); return lp,x
