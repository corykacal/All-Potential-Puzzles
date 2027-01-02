# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,r'<notes>\oks')
from core import *
import time
def weight(n,ws): return [x for x in bits(n) if sum(x) in ws]
import itertools
n=5; R=weight(n,(1,2))
cases=[]
for axis in [(0,0,1,1,2),(0,0,0,1,2),(0,0,0,1,1),(0,0,0,0,1),(0,0,0,0,0)]:
    seen=set()
    for s in itertools.product((1,-1),repeat=5):
        # normalise: reflecting an axis, permuting plates on an axis
        key=[]
        for a in range(3):
            g=[s[i] for i in range(5) if axis[i]==a]; p=g.count(1); key.append((len(g),max(p,len(g)-p)))
        key=tuple(sorted(key))
        if key in seen: continue
        seen.add(key); cases.append((axis,s))
for tog in (False,True):
    for axis,s in cases:
        for box in [(3,3,3)]:
            t=time.time(); st={}
            sol=find(R,n,axis,s,box,stats=st,together=tog)
            print('together' if tog else 'alone',axis,s,box,'FOUND '+check(R,n,axis,s,sol,tog) if sol else 'none',round(time.time()-t,1),'s')
            if sol:
                for r in show(n,axis,s,sol): print('  ',r)
            sys.stdout.flush()
