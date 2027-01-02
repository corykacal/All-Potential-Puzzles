from cg import *
import sys
for k,n,oth in [(5,2,(3,3)),(5,2,(4,4)),(5,2,(5,5)),(5,3,(4,4)),(6,2,(3,3,3)),(6,2,(3,3,4)),(6,2,(4,4,4))]:
    print('k',k,'A',n,oth,flush=True)
    show(solve(k,[direct(0,1,n)]+[free(x) for x in oth],unserved=[(0,(0,1))],limit=60))
