# The redesigned Latchkey key: squares of 14 mm, a low round head that rides over the front walls, a tip behind the back arm. latchkey-mesh.js of 11:41.
import sys
from lib import *
import time
t0=time.time(); c=.35; U=14; SH,SLOT=4.8-c-.25,4.8; WIDE,REACH,HEEL=U/2-.05-c,1.5*U-.65-c,U/2-.35-c; g=(11+2*(c+.05))/2; ARM,TIP,R,HIGH=5.4,5,13,5.6; top=g+ARM
def scene(way,state,walls=True,dt=8e-5,r=R):
    def arm(z0,z1): return box(-HEEL,REACH-2.5,-WIDE,WIDE,z0,z1)+box(REACH-3,REACH,-WIDE,WIDE,z0+2.5,z1-2.5)+''.join(f'<geom type="cylinder" size="2.5 {WIDE}" pos="{REACH-2.5} 0 {z}" euler="90 0 0"/>' for z in(z0+2.5,z1-2.5))
    k=arm(g,top)+arm(-top-TIP,-g)+box(-SH,SH,-SH,SH,-g-1,g+1)+f'<geom type="cylinder" size="{r} {HIGH/2}" pos="0 0 {top+HIGH/2}"/>'
    w=box(-80,160,SLOT,60,-3,3)+box(-80,160,-60,-SLOT,-3,3); e=U/2+.2
    if walls:
        w+=box(-80,160,-e-14,-e,3,8)+box(-80,160,-e-14,-e,-8,-3)
        if way=="across": w+=box(-80,160,3*U/2+.2,40,3,8)+box(-80,160,3*U/2+.2,40,-8,-3)+(box(-80,160,e,3*U/2-.2,-8,-3) if state=="in" else box(-80,160,e,3*U/2-.2,3,8))
        else: w+=box(-80,160,e,e+14,3,8)+box(-80,160,e,e+14,-8,-3)
    z=3-g+.02 if state=="in" else g-3-.02
    return build(w,free("key",k,pos=(0,0,z),euler=(0,0,{"along":0,"back":180,"across":90}[way])),dt=dt,gravity=(0,0,-G if state=="in" else G))
def test(sc,way,h,mu,T=.3,F=10):
    """h: height of the push above the middle of the KEY."""
    m,d=sc; setmu(m,mu); mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d); rr={"along":(-1,0),"back":(1,0),"across":(0,1)}[way]
    o=R if h>top else (WIDE if way=="across" else (HEEL if way=="along" else REACH-3)) if h<-top else 6
    p=Push(m,d,"key",(rr[0]*o,rr[1]*o,h),(1,0,0),fmax=F); X=[]; n=int(T/m.opt.timestep)
    for i in range(n): p.force(); mujoco.mj_step(m,d); X.append(d.xpos[1][0])
    return (X[-1]-X[n*3//4])/(n/4*m.opt.timestep)>50
print("critical friction of the NEW key",flush=True)
for name,state,h in(("pushed in, head, low (1 mm up)","in",top+1),("pushed in, head, middle","in",top+HIGH/2),("pushed in, head, top edge","in",top+HIGH-.5),("pulled out, head, middle","out",top+HIGH/2),("pulled out, tip, middle","out",-top-TIP/2),("pulled out, tip, end","out",-top-TIP+.5)):
    print(name,"|"," | ".join("%s %.2f"%(w,critical(lambda mu,sc=scene(w,state):test(sc,w,h,mu),lo=.05,hi=1.5,steps=5)) for w in("along","back","across")),"%.0fs"%(time.time()-t0),flush=True)

import runpy; runpy.run_path("dbgb.py")
