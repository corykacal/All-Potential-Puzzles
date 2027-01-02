# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,r'<notes>\oks')
from core import *
import time
def weight(n,ws): return [x for x in bits(n) if sum(x) in ws]
for n,axis,stroke,box in [(3,(0,1,2),(1,1,1),(2,2,2)),(4,(0,0,1,2),(1,-1,1,1),(3,3,3)),(4,(0,0,1,2),(1,1,1,1),(3,3,3)),(4,(0,0,1,2),(1,-1,1,1),(4,4,4)),(4,(0,0,1,1),(1,-1,1,-1),(4,4,4))]:
    R=weight(n,(1,2)); t=time.time(); st={}
    sol=find(R,n,axis,stroke,box,stats=st)
    print(n,axis,stroke,box,'found' if sol else 'none',round(time.time()-t,1),'s',st)
    if sol:
        print(check(R,n,axis,stroke,sol)); 
        for r in show(n,axis,stroke,sol): print('  ',r)
    sys.stdout.flush()
