import time,sys
from slider_pool import *
S,M,n=map(int,sys.argv[1:4])
for args in [dict(variant="good"),dict(variant="same_direction"),dict(variant="wrong_order"),dict(variant="one_middle"),dict(variant="good",skip=[(RD[0,1],RD[1,1]),(RD[0,0],RD[1,0])])]:
    t=time.time(); print(S,M,args,count_bad(n,1,settings=S,moments=M,**args),'/',n,round(time.time()-t,1),flush=True)
