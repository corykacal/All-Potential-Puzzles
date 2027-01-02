import sys, time, random
sys.path.insert(0,'/home/user/swarm/o_movers/lab'); sys.path.insert(0,'/home/user/swarm/o_movers/scratch')
from fractions import Fraction as F
from one_body import *
from explore1 import exact_cover
def full(P): return P._replace(sets=[tuple(range(P.n))])
for g,w in [(1,[(1,1)]),(1,[()])]:
    n,sets=subsets(g,w); P=plan(n,sets)
    # outside everything
    t=time.time()
    print('outside T',exact_cover(outside(P,set(range(P.n))),lambda X:not in_disc(full(P),0,X)),time.time()-t)
    for j in range(P.m+1):
        print('outside Omega',j,exact_cover(outside(P,set(P.sets[j])),lambda X:not in_disc(P,j,X)),time.time()-t)
    U=outside(P,set(range(P.n)))+inside_centre(P)+[u for p in range(P.n) for u in inside_ear(P,p)]
    print('complement of G',exact_cover(U,lambda X:not on_graph(P,X)),time.time()-t)
