# Latchkey: a key in a straight slot. Sizes from latchkey-mesh.js at gap 0.35. x is the way it slides, z = 0 the middle of the plate.
import sys,time
from lib import *
from functools import lru_cache
c=.35; SHAFT=3.6-c-.25; WIDE=4.95-c; REACH=14.35-c; GAP=6+5+2*(c+.05); g=GAP/2; ARM=6; RING=g+ARM+16      # ring middle above the middle of the key
t0=time.time()
def key(collar=None,ring=RING,wide=WIDE,back=None):
    no='contype="0" conaffinity="0"'
    def arm(z0): # bar with a round end
        return box(-SHAFT,REACH-2.5,-wide,wide,z0,z0+ARM)+box(REACH-3,REACH,-wide,wide,z0+2.5,z0+ARM-2.5)+''.join(f'<geom type="cylinder" size="2.5 {wide}" pos="{REACH-2.5} 0 {z}" euler="90 0 0"/>' for z in (z0+2.5,z0+ARM-2.5))
    s=arm(g)+arm(-g-ARM)+box(-SHAFT,SHAFT,-SHAFT,SHAFT,-g-1,g+1)
    s+=f'<geom type="cylinder" size="13 {WIDE}" pos="0 0 {ring}" euler="90 0 0" density="{RHO*.9}" {no}/>'+box(-10,10,-WIDE,WIDE,g+5.3,g+ARM+5,no)
    if collar: # round skirt that rides on the wall tops: (radius, height above the middle of the key)
        r,z=collar; s+=f'<geom type="cylinder" size="{r} 1.5" pos="0 0 {z+1.5}"/>'
    if back: r,z=back; s+=f'<geom type="cylinder" size="{r} 1.5" pos="0 0 {-z-1.5}"/>'
    return s
def scene(way,state,walls,dt=4e-5,**kw):
    w=box(-80,160,3.6,50,-3,3)+box(-80,160,-50,-3.6,-3,3)
    if walls in("front","both"):
        w+=(box(-80,160,5.2,15,3,8)+box(-80,160,-15,-5.2,3,8)) if way!="across" else box(-80,160,-15,-5.2,3,8)+box(-80,160,15.2,25,3,8)
    if walls in("back","both"): w+=box(-80,160,5.2,15,-8,-3)+box(-80,160,-15,-5.2,-8,-3)
    if walls=="frontover": w+=box(-80,160,5.2,15,3,8)+box(-80,160,-15,-5.2,3,8)
    z=-g+3+.02 if state=="in" else g-3-.02
    turn={"along":0,"back":180,"across":90}[way]
    return build(w,free("key",key(**kw),pos=(0,0,z),euler=(0,0,turn)),dt=dt,gravity=(0,0,-G if state=="in" else G))
def rear(way): return {"along":(-1,0),"back":(1,0),"across":(0,1)}[way]
def test(way,state,walls,h,mu,F=10,T=.45,full=False,**kw):
    """h: height of the push above the middle of the plate when the key stands straight."""
    m,d=scene(way,state,walls,**kw); z=-g+3 if state=="in" else g-3
    r=rear(way); off=WIDE if way=="across" else (min(15,abs(15**2-min(abs(h-z-kw.get('ring',RING)),15)**2)**.5) if h-z>kw.get('ring',RING)-15 else 5)
    p=Push(m,d,"key",(r[0]*off,r[1]*off,h-z),(1,0,0),fmax=F); setmu(m,mu); mujoco.mj_forward(m,d)
    n=int(T/m.opt.timestep); X=[];Fs=[]; lean=0
    for i in range(n):
        p.force(); mujoco.mj_step(m,d); X.append(d.xpos[1][0]); Fs.append(p.f/N)
        if d.xmat[1][8]<.3: break
    q=len(X)*3//4; speed=(X[-1]-X[q])/((len(X)-q)*m.opt.timestep); lean=np.degrees(np.arccos(min(1,d.xmat[1][8])))
    ok=speed>50 and len(X)==n
    return (ok,X[-1],speed,lean,float(np.median(Fs[q:])),float(max(Fs[q:]))) if full else ok
if __name__=="__main__":
    print("heights above the middle of the plate; ring middle is at %.1f pushed in, %.1f pulled out; plate face at 3"%(RING-g+3,RING+g-3))
    for way in("along","back","across"):
        for state in("in","out"):
            for walls in(["none"] if way!="across" else ["none","back" if state=="in" else "frontover"]):
                h=RING+(-g+3 if state=="in" else g-3); row=[]
                for mu in(.2,.3,.4,.5,.6):
                    ok,x,sp,lean,F,Fm=test(way,state,walls,h,mu,full=True); row.append(("moves %.2fN"%F if ok else "JAMS")+" lean %.0f"%lean)
                print(way,state,walls,"h=%.1f"%h,"|"," | ".join(row),"%.0fs"%(time.time()-t0),flush=True)
