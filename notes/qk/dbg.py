# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,'lab')
from quarter_key import *
for g in (200,300,400,500):
    S=replace(Size(),gap=g); M=marks(S); v=lift(S)
    print(g,'same_wall',same_wall(S),'barriers',float(barriers(S)),'skew',skew(S),'slip',slip(S))
    prev=None
    for i in range(LOW,HIGH,10):
        h=held(S,i,S.wall+v,M); d=probes(S,i,v)
        sw=round(float(sideways(S,i))) if not h else None
        k=(h,d,sw is not None and sw>0)
        if k!=prev: print('  ',round(angle(i),1),k,sw, reach_left(S,i) if i>0 else None, reach_right(S,i) if i>0 else None); prev=k
