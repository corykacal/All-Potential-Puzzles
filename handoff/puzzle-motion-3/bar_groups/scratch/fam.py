import sys,random,time
sys.path.insert(0,'/home/user/swarm/bar_groups/lab')
from bar_groups import *
cx=Complex(*bars_to_squares(*GENUS_TWO))
def fams(order):
    cross,out=cx.crossings(),[]
    for w in order:
        for f in out:
            if all(frozenset((w,u)) not in cross for u in f) and cx._simple(f|{w}):
                f.add(w);break
        else: out.append({w})
    return [frozenset(f) for f in out]
t=time.time();n=0;best=None
rng=random.Random(1)
while time.time()-t<25:
    o=list(cx.walls); rng.shuffle(o); f=fams(o); n+=1
    m,pose=cx.machine(f)
    k=len(set(pose.values()))
    if k==126:
        r=report(cx,f)
        if best is None or (r['exact'],-r['parts'])>(best[0]['exact'],-best[0]['parts']): best=(r,f); print(n,round(time.time()-t,1),r,[sorted(x) for x in f],flush=True)
print('tries',n,'best',best)
