from cg import *
import sys
for k,n,oth in [(3,2,(3,3)),(3,2,(4,4)),(3,3,(4,4)),(4,2,(3,3)),(4,2,(4,4)),(3,2,(3,3,3)),(4,2,(3,3,3)),(5,2,(3,3,3))]:
    print('k',k,'A',n,oth)
    show(solve(k,[direct(0,1,n)]+[free(x) for x in oth],unserved=[(0,(0,1))],limit=60))
