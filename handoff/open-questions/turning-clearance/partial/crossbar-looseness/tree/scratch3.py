import sys; sys.path.insert(0,"lab")
from crossbar_tilt import *
for make,s in ((flush,(2,2,5)),(drawers,(2,3,4))):
  for st in ({},BETTER[make]):
    q=make(*s,**st)
    for mat in MATERIAL: print(make.__name__,bool(st),mat,{k:round(v,3) for k,v in bending(q,100,mat).items()})
