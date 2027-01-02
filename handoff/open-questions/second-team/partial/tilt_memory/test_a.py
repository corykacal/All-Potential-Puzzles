import random, time
from tilt_memory import *
# 1. tilt() against unit steps
rng=random.Random(5)
def walk(block,x,steps):
    s=block.start_state(x); n=0
    for _ in range(steps):
        d=rng.randrange(6)
        t=tilt(block.tracks,block.near,s,d)
        if max(abs(a-b) for p,q in zip(s,t) for a,b in zip(p,q))<250:
            u=tilt_by_steps(block.tracks,block.near,s,d)
            assert u==t; n+=1
        s=t
    return n
for name,n,e,st in SMALL[:3]:
    _,_,b=build(n,e)
    x=tuple((st>>i)&1 for i in range(n))
    print(name,'tilts compared',walk(b,x,1500))
# 2. random puzzles with 2 bits
t0=time.time()
for seed in range(12):
    rng2=random.Random(seed)
    alle=[(u,v) for u in range(4) for v in range(4) if u!=v]
    e=sorted(rng2.sample(alle,rng2.randint(2,7)))
    report(f'random {seed} {e}',2,e,e[0][0])
    print(round(time.time()-t0))
