import time
from rule_kinds import *
P4 = rel(3,[(0,0,0),(1,0,0),(1,1,0),(1,1,1),(0,1,1)])
t=time.time(); st, K = closure([P4,OR,NAND], verbose=True); print(st, len(K), time.time()-t)
