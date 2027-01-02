import sys; sys.path.insert(0,"lab")
from crossbar_tilt import *
for make,size in ((flush,(2,2,5)),(flush,(3,3,5)),(drawers,(2,3,4)),(drawers,(3,3,4)),(drawers,(4,4,5))):
    for st in ({},BETTER[make]):
        q=make(*size,**st)
        for e in (0,.1,.2):
            s=space(q,e); 
            p=s["play"]; pl=[(p,p)]
            print(make.__name__,size,bool(st),e,"old %.2f new %.2f planeonly %.2f"%(margins(q,e)["cheat"],margin(q,e),margin(q,e,ends=pl)),
              " ".join(f"{k}={v:.3f}" for k,v in s.items() if k!="ends"), "ends",[tuple(round(a,2) for a in t) for t in s["ends"]], {k:round(v,2) for k,v in margins(q,e).items() if k in("dx","dy")})
