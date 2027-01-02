import sys,time
sys.path.insert(0,'/home/user/swarm/curvature_rule/lab'); sys.dont_write_bytecode=True
import curvature_rule as cr
from collections import Counter
from onepart import setup,solve,hull
t=time.time(); F=setup(5); reps=[int(x) for x in open('failclasses.txt')]
mixed={int(x) for x in open('mixed5.txt')}
C=Counter(); loops=[]
for r in reps:
    R=[v for v in range(32) if r>>v&1]
    w=cr.loop_words(5,R)
    if w is None: C['not free']+=1; loops.append(r); continue
    if not any(w.values()): C['no loop']+=1; continue
    C['loop']+=1; loops.append(r)
print(C,round(time.time()-t,1))
open('failloops.txt','w').write('\n'.join(map(str,loops)))
print(Counter(len([v for v in range(32) if r>>v&1]) for r in loops))
