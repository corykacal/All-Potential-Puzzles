import sys,time
sys.path.insert(0,'/home/user/swarm/bar_groups/lab')
from bar_groups import *
cx=Complex(*bars_to_squares(*GENUS_TWO))
for seed in range(6):
    t=time.time(); f=search_families(cx,seed,300); print(seed,round(time.time()-t,2),f and (len(f),[sorted(x) for x in f]),flush=True)
