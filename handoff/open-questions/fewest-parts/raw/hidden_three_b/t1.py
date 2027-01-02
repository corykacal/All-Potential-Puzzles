import time
from hidden_three_tokens import *
for plan in [[(0,{0}),(0,{1}),(1,{2})],[(0,{0,1}),(1,{1,2})],[(0,{0}),(0,{1}),(1,{2}),(1,{3})],[(0,{0,1}),(0,{2}),(1,{1,3})],[(0,{0}),(0,{1}),(1,{2}),(1,{1})]]:
    if not separated(plan): print("not sep",plan); continue
    t=time.time(); m=tokens(plan); assert (len(plan),len(m.names))==size(plan)
    P=poses(m); print(plan,size(plan),len(P),round(time.time()-t,1),flush=True)
    if len(P)<9e5: print(faults(m),round(time.time()-t,1),flush=True)
