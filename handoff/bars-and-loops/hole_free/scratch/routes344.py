import sys
sys.path.insert(0,'/home/user/swarm/hole_free/lab')
from test_hole_free_small import *
import hole_free as H
def routes(cube):
    P=legal(cube);near={p:[q for q in around(p) if q in P] for p in P};br=[p for p in P if len(near[p])>2]
    out=[]
    for p in br:
        for q in near[p]:
            path=[p,q]
            while path[-1] not in br:
                n=[r for r in near[path[-1]] if r!=path[-2]]
                if not n: break
                path.append(n[0])
            out.append(path)
    return br,out
cube=(("oooo", "#ooo", "oooo"), ("oooo", "#ooo", "oooo"),("#ooo", "oo#o", "o###", "oo##"))
br,out=routes(cube);print(br)
for r in out[:3]: print(len(r)-1,r)
br,out=routes(H.two_combs(2,3));print(br)
for r in out[:3]: print(len(r)-1,r)
