import time
from flows import run
from patch import patches
from itertools import permutations
from collections import Counter
t=time.time(); fl=run(8); print(len(fl),time.time()-t)
print(all(sum(map(abs,r))==x+2 for E,c,rs in fl for r,x in zip(rs,c)))
seen={}
res=Counter()
memo={}
def canon(E,col):
    h=max(max(e) for e in E)+1; best=None
    for p in permutations(range(h)):
        for s in (1,-1):
            k=tuple(sorted(((p[a],p[b]),s*x) if p[a]<p[b] else ((p[b],p[a]),-s*x) for (a,b),x in zip(E,col)))
            if best is None or k<best: best=k
    return h,best
for E,c,rs in fl:
    mins=[]
    V=sorted({v for e in E for v in e}); E=[(V.index(a),V.index(b)) for a,b in E]
    for j in range(3):
        col=tuple(r[j] for r in rs)
        h,k=memo.get((tuple(E),col)) or canon(E,col); memo[tuple(E),col]=(h,k)
        if (h,k) not in seen:
            for F in range(1,14):
                o=patches({e:(x,) for e,x in k},h,h+4,0,F)
                if o: break
            seen[h,k]=F,len(o)
        mins.append(seen[h,k][0])
    res[h,len(E),tuple(sorted(mins)),sum(mins)]+=1
for k,v in sorted(res.items(),key=lambda x:x[0][3]): print(k,v)
print(time.time()-t)
