import sys
sys.path.insert(0,'/home/user/swarm/one_handle/lab')
from one_handle import *
import random,time
rng=random.Random(2)
def rp(n,block):
    m=list(range(n)); rng.shuffle(m)
    return tuple(None if rng.random()<block else c for c in m)
t=time.time()
for k in range(12):
    sizes=rng.choice([(2,),(3,),(2,2),(3,2),(4,)])
    pieces=[[rp(n,rng.choice((0,0.3))) for _ in range(2)] for n in sizes]
    a=check(machine(pieces),pieces); b=check(machine(pieces,False),pieces)
    f=track_machine(pieces,[fork_track(n) for n in sizes])
    c=check(f,pieces)
    print(sizes,a,b,c,f.sizes(),round(time.time()-t,1),flush=True)
for n in (2,3,4):
    pieces=[[tuple((c+r)%n for c in range(n)) for r in (1,n-1)]]*2 if n<4 else [[tuple((c+1)%n for c in range(n))]]
    f=track_machine(pieces,[ring_track(n)]*len(pieces)); print('ring',n,f.sizes(),check(f,pieces),round(time.time()-t,1),flush=True)
