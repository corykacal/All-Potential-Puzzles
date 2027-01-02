import sys; sys.path.insert(0,'../lab')
import random, endless_bars as eb, test_endless_bars as t
rng=random.Random(7)
for _ in range(25):
    prog=t.random_program(rng,rng.randrange(2,4)); c=("s0",rng.randrange(3),rng.randrange(3)); cap=rng.choice([3,5])
    near,hq=t.undirected_runs(prog,c,cap); m=eb.FourBars(prog); f=m.flood(m.pose(c),(4*cap,2*cap))
    rest={(m.u[u][1],x//4,y//2) for u,v,x,y in f if x%4==0}; want=set(t.weighted(near,hq,c,dict(zero=1,change=1)))
    if rest!=want: print(prog,c,cap,sorted(rest-want),sorted(want-rest)); break
