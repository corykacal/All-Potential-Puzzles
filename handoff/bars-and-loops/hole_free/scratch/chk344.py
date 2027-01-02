import sys
sys.path.insert(0,'/home/user/swarm/hole_free/lab')
from test_hole_free_small import *
cube=(("oooo", "#ooo", "oooo"), ("oooo", "#ooo", "oooo"),("#ooo", "oo#o", "o###", "oo##"))
P=legal(cube); core=set(P)
while True:
    t=[p for p in core if sum(q in core for q in around(p))<2]
    if not t:break
    core-=set(t)
print(len(P),len(core),sorted(P-core),[p for p in core if sum(q in core for q in around(p))>2])
import time
a=time.time();print(most_loops(3,4,8,corridors=True),time.time()-a)
