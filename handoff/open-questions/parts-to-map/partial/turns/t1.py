import json,sys,time
from turns import *
def bar_slot(H,w_goal,W=.2):  # bar 40x6x4 between two plates, height H
    return dict(parts=[dict(name="Slot",fixed=True,boxes=[[-60000,-60000,-5000,60000,60000,0],[-60000,-60000,H,60000,60000,H+5000]]),
      dict(name="Bar",boxes=[[-20000,-3000,100,20000,3000,4100]])],
      turn=dict(stop={"Bar":["x","y","rz"]},tilt={"Bar":[W,W,W]},room={"Bar":[[-1000,-1000,-3000],[1000,1000,3000]]}),
      goal=dict(tilt={"Bar":[[None,w_goal,None],[None,None,None]]}))
import math
H=4600
# max pitch: 4 cos a + 40 sin a = 4.6
lo,hi=0,.3
for _ in range(60):
    m=(lo+hi)/2
    if 4*math.cos(m)+40*math.sin(m)<4.6: lo=m
    else: hi=m
print("closed form pitch",lo,"tan half",math.tan(lo/2))
t=math.tan(lo/2)
for f in (.9,.98,1.02,1.1):
    d=bar_slot(H,t*f)
    d["turn"]["tilt"]={"Bar":[.3,.3,.001]}
    r=solve(d,seconds=60,check=True,verbose=True)
    print(f,short(r))
