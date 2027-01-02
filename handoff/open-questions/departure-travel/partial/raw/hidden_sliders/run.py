import time,sys
from slider_pool import *
for args in [dict(variant="good"),dict(variant="good",settings=5,moments=7),dict(variant="same_direction"),dict(variant="wrong_order"),dict(variant="one_middle"),dict(variant="good",skip=[(RD[0,1],RD[1,1]),(RD[0,0],RD[1,0])])]:
    t=time.time(); n=300; print(args,count_bad(n,1,**args),'/',n,round(time.time()-t,1),flush=True)
