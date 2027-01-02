from crossbar_triangle import *
from fractions import Fraction as Q
import time
t=Triangle(1,1,1)
s={p:0 for p in t.names()}
for al,dep in []:
    for st in (1,2):
        a=time.time(); print(al,dep,st,free_plates_part(t,al,dep,s,st),round(time.time()-a,1))
rng=random.Random(3)
for n in (1,2,3,4):
    for dens in (.2,.5,1):
        t=Triangle(n,1,1,random_tables(n,1,dens,rng))
        for stop in positions(t,64,rng):
            if t.good(stop) or dens==1:
                if not t.good(stop): continue
                assert apart_in_one_piece(t,Q(3,4),Q(1,4),stop)
                assert all(connected(p) for p in slim(t,Q(3,4),Q(1,4)))
t=Triangle(2,1,1,{(F,0,0):{(0,1),(1,0),(1,1)} for F in range(3)}); s={p:0 for p in t.names()}
print(apart_in_one_piece(t,Q(3,4),Q(1,4),s),apart_in_one_piece(t,Q(3,4),Q(26,100),s))
c,b=split_frame(t); print(connected(c),[connected(x) for x in b], collide(c,b[0]), collide(b[0],b[1]))
vol=lambda bs:sum((h[0]-l[0])*(h[1]-l[1])*(h[2]-l[2]) for l,h in bs)
