import sys
from birdcage import *
L=(("top ring, straight up",(0,0,98),(0,0,1)),("top ring, 20 degrees off",(0,0,98),(.34,0,.94)),("top ring, 20 degrees off, other way",(0,0,98),(0,.34,.94)),("one bar, 27 mm off",(27,0,33),(0,0,1)),("one collar, 66 mm off",(0,66,3),(0,0,1)),("between two collars, 45 mm off",(0,-45,3),(0,0,1)))
for tag,kw in (("as built, edges cut .8 at 45",{}),("steep lead: .8 in, 3 high",dict(gt=3,rt=3)),("no grooves to catch in",dict(rings=())),("no grooves, guide 45 high",dict(rings=(),guide=45))):
    sc=scene(**kw)
    for n,at,way in L[1:]: print("LIFT",tag,"|",n,"| critical %.2f"%critical(lambda mu:lift(sc,mu,at,way,T=.13)[0],steps=4,hi=1.25),"%.0fs"%(time.time()-t0),flush=True)
