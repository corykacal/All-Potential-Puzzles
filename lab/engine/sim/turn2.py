import sys
from birdcage import *
sc=scene(); 
for e in(5,10,15): print("LIFT at the top ring, straight up, %d mm off the middle: critical %.2f"%(e,critical(lambda mu:lift(sc,mu,(e,0,98),T=.13)[0],steps=4,hi=1.25)),"%.0fs"%(time.time()-t0),flush=True)
sc=scene(loose=True)
def run1(n,**kw):
    for mu in(.3,.5,.6):
        r=twist(sc,mu,T=.12,**kw); print("TURN",n,"| mu %.1f"%mu,"turns" if r[1]>7 else "JAMS","went %.1f mm, %.2f N, leans %.1f"%r[1:],"%.0fs"%(time.time()-t0),flush=True)
run1("finger and thumb at the head",h=H-3,pair=True)
run1("finger and thumb, 5 N pressing the cage down",h=H-3,pair=True,press=5)
run1("one finger, 20 mm up",h=20)
