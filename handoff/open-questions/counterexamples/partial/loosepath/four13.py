import random,time
import four
from four import *
rng=random.Random(4)
orig=four.dirs
def pick(g,rng,q):
    best=None
    for _ in range(150):
        u=orig(g,rng,q)
        try: n=[len(records(g,u,*p)) for p in P3]
        except AssertionError: continue
        if n[1]==0 or n[2]==0: continue
        if best is None or sum(n)<best[0]: best=(sum(n),u)
    return best[1]
four.dirs=pick
for n,fs in {'two triangles':[(0,1,2),(0,2,3)],'two triangles at a point':[(0,1,2),(2,3,4)],'disjoint':[(0,1,2),(3,4,5)]}.items():
    T=time.time(); print(n,check(fs,rng,1009,30,20),round(time.time()-T),flush=True)
