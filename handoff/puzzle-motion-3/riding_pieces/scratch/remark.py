import sys; sys.path.insert(0,'lab')
import riding_pieces as r
from math import prod
def F(m,h):
    f=m.places[h]; c=m.carrier[h]
    while c and c[0]=='h': f*=m.places[c[1]]; c=m.carrier[c[1]]
    return f
for m in [r.three(),r.plate(),r.plate(False)]+[r.teams(k) for k in range(4,10)]+[r.hands(k) for k in range(3,7)]:
    b=len(m.places)+sum(F(m,h) for h in range(len(m.places)))
    assert m.k<=b; print(m.k,b,end='; ')
