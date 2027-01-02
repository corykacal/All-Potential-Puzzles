import sys, random
sys.path.insert(0,'/home/user/swarm/one_handle/lab')
from one_handle import *
from itertools import combinations
rng=random.Random(5)
maps=[m for m in product((None,0,1,2),repeat=3) if len([c for c in m if c is not None])==len({c for c in m if c is not None})>=2]
def count_short(pieces,start,goal):
    both=[[m for m in p]+[undo(m) for m in p] for p in pieces]
    d,_=distances(pieces,start); n={start:1}
    for x in sorted(d,key=d.get):
        for s in range(4):
            y=follow(both,x,s)
            if y is not None and d[y]==d[x]+1: n[y]=n.get(y,0)+n[x]
    return n[goal]
best=[]
import time
t=time.time()
while time.time()-t<25:
    pieces=[(rng.choice(maps),rng.choice(maps)) for _ in range(3)]
    d,_=distances(pieces,(0,0,0))
    for goal in d:
        if not d[goal]==10 or 0 in goal: continue
        one=[distances([p],(0,))[0][(g,)] for p,g in zip(pieces,goal)]
        two=[distances([pieces[i] for i in t2],(0,0))[0][tuple(goal[i] for i in t2)] for t2 in combinations(range(3),2)]
        if max(two)>1: continue
        pas=sum(1 for p in pieces for m in p for c,x in enumerate(m) if x is not None and x!=c)
        best.append((max(two),pas,count_short(pieces,(0,0,0),goal),d[goal],one,two,pieces,goal,solution(pieces,(0,0,0),goal),len(d)))
best.sort(key=lambda b:(b[2],b[1],b[9]))
for b in best[:10]: print(b)
print(len(best))
