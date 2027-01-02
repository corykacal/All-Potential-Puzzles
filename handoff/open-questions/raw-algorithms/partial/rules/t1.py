import time
from rule_kinds import *
NAE = rel(3,[p for p in range(8) if p not in (0,7)])
P4 = rel(3,[(0,0,0),(1,0,0),(1,1,0),(1,1,1),(0,1,1)])
for R in [NAE, P4]:
    for h in [1,2,3]:
        t=time.time(); r = search([R,OR,NAND], OR3, hidden=h, limit=300000); print(h, r, time.time()-t)
        if r and r!='limit': break
