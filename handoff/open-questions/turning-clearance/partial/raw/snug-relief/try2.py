from crossbar_triangle import *
from fractions import Fraction as Q
t=Triangle(2,1,1,{}); 
for stop in positions(t,64,random):
    plates,(corner,blocks)=slim(t,Q(3,4),Q(1,4)),split_frame(t)
    units=[moved(plates[F], t.along(F, stop[F, 0])) + blocks[F] for F in range(3)]
    parts=units+[corner]
    pre=[(i,j) for i,j in combinations(range(4),2) if collide(parts[i],parts[j])]
    bad=[]
    still=dict(enumerate(parts)); h=Q(1,4); far=100
    for who,axis,d in [(0,2,-h),(0,1,3),(0,2,-far),(1,0,-far),(2,1,-far)]:
        path=swept(still[who],t.along(axis,d))
        hit=[(p,[(a,b) for a in path for b in still[p] if meets(a,b)][:1]) for p in still if p!=who and collide(path,still[p])]
        if hit: bad.append((who,axis,d,hit))
        still[who]=moved(still[who],t.along(axis,d))
    print(list(stop.values()),pre,bad[:1])
