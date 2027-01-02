import sys; sys.path.insert(0,'/home/user/swarm/turning_stops/lab')
from turning_stops import *
from fractions import Fraction as F
from math import factorial,cos,pi
# sample points: generic points inside lens copies
def starts(n,m):
    # not rational for n=3: use exact rotated points instead
    lens=(F(7),F(1,5),F(7))
    return lens
def count(n,m,d2,limit=100000):
    lens=tuple(Q3(c) for c in (F(7),F(1,5),F(36,5)))
    r1,r2=exact_turn(0,n),exact_turn(1,m)
    pts=[];v=lens
    for k in range(n): pts.append(v); v=mat_vec(r1,v)
    v=mat_vec(r2,lens)
    for k in range(m-1): pts.append(v); v=mat_vec(r2,v)
    pts.append(tuple(Q3(c) for c in (F(1,9),F(1,7),F(5))))
    pts.append(tuple(Q3(c) for c in (F(5),F(1,7),F(1,9))))
    class P: pass
    import turning_stops as T
    return T.flood_stops(n,m,d2,pts,limit)
import turning_stops as T
_old=T.Q3
for n,m,d in [(2,2,F(1,3)),(2,3,F(1,3)),(3,3,F(1,4)),(3,3,F(9,40)),(2,4,F(2,5)),(3,4,F(2,5)),(2,6,F(9,20))]:
    print(n,m,d,count(n,m,(d,d)),n*m*factorial(n+m-1)//2)
