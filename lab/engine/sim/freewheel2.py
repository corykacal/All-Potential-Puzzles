# slow pushes: at high speed the small knocks at the far end of the row are multiplied round the bends
import sys
from freewheel import *
sc=scene(dt=8e-5,arcn=16)
for mu,v,T in((.3,10,.6),(.3,5,1.2),(.4,5,1.2),(.5,5,1.2),(.6,5,1.2)): print("friction %.3f at %d mm/s"%(mu,v),"turns %s, middle %.2f N, high %.2f N, went %.1f"%push(mu,v=v,T=T,sc=sc),"%.0fs"%(time.time()-t0),flush=True)
