import sys
from itertools import permutations
maps=[]
for p in permutations(range(5)):
    q=[sum((v>>i&1)<<p[i] for i in range(5)) for v in range(32)]
    maps+=[[1<<(x^g) for x in q] for g in range(32)]
codes=sorted({int(l) for k in range(8) for l in open('fail_%d.txt'%k)})
done=set(); reps=[]
for r in codes:
    if r in done: continue
    pl=[v for v in range(32) if r>>v&1]
    done.update(sum(m[v] for v in pl) for m in maps); reps.append(r)
open('failclasses.txt','w').write('\n'.join(map(str,reps)))
print(len(codes),'rules',len(reps),'classes')
