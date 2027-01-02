# 1. Stopper: at which tip do blocks slide by their own weight? 2. Freewheel: one peg with its real foot and lips, pushed at the height a finger touches.
import sys
from lib import *
import math,time
t0=time.time()
def slides(size,ang,mu,corner=False,gap=.45):
    """A block in a lane with gap at its sides. corner: the box is also rolled 45 degrees, so the block lies on floor and wall."""
    a=math.radians(ang); L,W,H_=size; side=.707 if corner else 0; gr=(G*math.sin(a),G*math.cos(a)*side,-G*math.cos(a)*(.707 if corner else 1))
    w=box(-60,300,-60,60,-10,0)+box(-60,300,W/2+gap,W/2+10,0,60)+box(-60,300,-W/2-10,-W/2-gap,0,60)
    m,d=build(w,free("b",box(-L/2,L/2,-W/2,W/2,0,H_)),dt=1e-4,gravity=gr); setmu(m,mu); mujoco.mj_forward(m,d)
    for _ in range(2500): mujoco.mj_step(m,d)
    up=d.xmat[1][8]; x=d.xpos[1][0]; return ("topples" if up<.8 else "slides" if x>3 else "stays")
def angle(size,mu,**k):
    lo,hi=5,85
    for _ in range(7):
        mid=(lo+hi)/2
        if slides(size,mid,mu,**k)=="stays": lo=mid
        else: hi=mid
    return "%.0f %s"%(hi,slides(size,hi,mu,**k))
for name,s,k in (("one cube",(15.55,15.55,15.55),{}),("bar of 3 across",(15.55,47.55,15.55),{}),("2 high",(15.55,15.55,31.55),{}),("3 high",(15.55,15.55,47.55),{}),("one cube, box tipped over a corner",(15.55,15.55,15.55),dict(corner=True))):
    print(name,"|"," | ".join("mu %.1f: %s"%(mu,angle(s,mu,**k)) for mu in(.3,.5,.6)),flush=True)
def peg(h,turned=False,c=.35):
    F=8.85; w=box(-90,190,-40,40,-10,0)+box(-90,190,9.2,20,0,6)+box(-90,190,-20,-9.2,0,6)+box(-90,190,4.5,20,2.8,5.8)   # floor, lane walls, flat home plate on one side
    # sloped lip on the other side: underside from 2.1 mm up at the wall to 4.8 mm at 6.5 mm off the middle
    w+=f'<geom type="mesh" mesh="lip"/>'; V=[(x,y,z) for x in(-90,190) for y,z in((-9.3,2.0),(-9.3,5.8),(-6.5,5.8),(-6.5,4.8))]
    m,d=build(w,free("p",f'<geom type="cylinder" size="{F} 1.2" pos="0 0 1.2" mass="3"/>'),extra='<asset><mesh name="lip" vertex="'+' '.join('%g %g %g'%v for v in V)+'"/></asset>'); p=Push(m,d,"p",(0,0,h),(1,0,0),fmax=10)
    return critical(lambda mu:run(m,d,p,.1,mu=mu)[0]>5,steps=7)
for n,h in(("bell, middle of the skirt",9.3),("mushroom, rim",13.2),("pin, top",17)): print("Freewheel peg,",n,"%.1f mm over the floor: critical %.2f"%(h,peg(h)),"%.0fs"%(time.time()-t0),flush=True)
