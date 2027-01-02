import sys; sys.path.insert(0,"lab")
from crossbar_tilt import *
q=still(.35); p0=only_side_play(q); print("side",p0)
for sz in ((2,2,5),(3,3,5),(4,4,5),(2,2,3),(2,2,7)):
  for e in (0,.1,.2):
    qq=flush(*sz); print(sz,e,{k:round(v,3) for k,v in turning(qq,only_side_play(qq,e),e).items()})
def thr(f,lo=1,hi=3): 
    a,b=lo,hi
    for _ in range(40):
        m=(a+b)/2
        if f(m)>=-1e-9: b=m
        else: a=m
    return b
print("cheat begins, no lid",thr(lambda p:cheat_gap(p)))
lid=math.asin(.7/(2*still(.35)["Hx"]-12.5-.35-9)); print("lid turn",lid,"cheat",thr(lambda p:cheat_gap(p,lid)))
g=roll_gain(still(.35)); print("roll gain",g,"cheat roll",thr(lambda p:cheat_gap(p,0,g)),"both",thr(lambda p:cheat_gap(p,lid,g)))
# proven side: with lid and tilt ; old planar formula
good=lambda c: margin(still(c),0,0)>0
print("proved up to (space)",last(good,0,3))
import tolerance as T
def planar(c,grip):
    q=still(c,grip=grip); lo,up,_=guides(q)
    d=T.drift({**q,"lift":-.1 if not grip else -.1-grip/2},0,0)  # room 0
    return d
for grip in (0,.35): print("old planar formula up to, grip",grip,last(lambda c:(lambda d:T.blocked(still(c),d["dx"],d["dy"],0))(planar(c,grip)),0,3))
