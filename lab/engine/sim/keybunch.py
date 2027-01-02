# Key Bunch: one key is pulled, its tooth has to lift the ring by one step (4 mm) while other teeth stop the ring from going along.
# x along the keys, y up (the way the ring rides), z across the three keys. Sizes from keybunch-mesh.js, gap 0.35, 5 ring heights.
import sys,time
from lib import *
import math
t0=time.time(); CORE,STEP,THICK,CUT=5,4,6,1.4; c=.35; Y=2*CORE+4*STEP+2*c; Zo=18.2+2*.2; T=7; R=Y/2+8.5
def prism(name,poly,z0,z1): return f'<mesh name="{name}" vertex="'+' '.join(f'{x} {y} {z}' for z in(z0,z1) for x,y in poly)+'"/>'
def scene(a,hold,lift0=0,chamfer=False,mass=5,dt=2e-5):
    """a: flank angle from the sliding direction. hold: 'same' = the stop teeth of the other keys touch the ring at the same edge, 'other' = at the opposite edge."""
    k=.8; h=T/2
    # ring: inner faces at y = +-Y/2 about its own middle, with .8 mm bevels; two side walls
    up=[(-h,Y/2+k),(-h+k,Y/2),(h-k,Y/2),(h,Y/2+k),(h,R),(-h,R)]; lo=[(x,-y) for x,y in up][::-1]
    top=CORE+2*STEP      # upper edge of every key where the ring hangs now (ring in the middle height)
    run=STEP/math.tan(math.radians(a)) if a<89.9 else 0; x0=h+.3
    fl=[(x0,top-3),(x0,top),(x0+run,top+STEP),(x0+run+30,top+STEP),(x0+run+30,top-3)] if not chamfer else [(x0,top-3),(x0,top+STEP-CUT),(x0+CUT,top+STEP),(x0+30,top+STEP),(x0+30,top-3)]
    assets='<asset>'+prism("up",up,-Zo/2-3,Zo/2+3)+prism("lo",lo,-Zo/2-3,Zo/2+3)+prism("fl",fl,-3,3)+'</asset>'
    at=(0,top-Y/2+.01+lift0,0)
    ring=free("ring",'<geom type="mesh" mesh="up" mass="%g"/><geom type="mesh" mesh="lo" mass="%g"/>'%(mass*.35,mass*.35)+box(-h,h,-Y/2,Y/2,Zo/2,Zo/2+6,'mass="%g"'%(mass*.15))+box(-h,h,-Y/2,Y/2,-Zo/2-6,-Zo/2,'mass="%g"'%(mass*.15)),pos=at)
    # the pulled key: middle of the stack, moves to -x. Under the ring its edge is flat at `top`.
    key=f'<body name="key"><joint type="slide" axis="1 0 0"/>'+box(-40,x0+.01,-CORE,top,-3,3,'mass="15"')+'<geom type="mesh" mesh="fl" mass="5"/></body>'
    # the other two keys: stand still. They touch the ring only on its left side.
    w=''
    for z in(-6.1,6.1):
        w+=box(-60,60,-CORE,top-.05,z-3,z+3)
        w+=box(-60,-h-.05,0,top+2*STEP,z-3,z+3) if hold=="same" else box(-60,-h-.05,-CORE-4*STEP-6,0,z-3,z+3)
    return build(w,ring+key,dt=dt,gravity=(0,-G,0),extra=assets)
def lifts(a,hold,mu,F=10,full=False,**kw):
    m,d=scene(a,hold,**kw); p=Push(m,d,"key",(0,0,0),(-1,0,0),fmax=F); setmu(m,mu); mujoco.mj_forward(m,d); y0=d.xpos[1][1]; Fs=[]
    need=.3+(STEP/math.tan(math.radians(a)) if a<89.9 else 2)+1; n=int((need/100+.03)/m.opt.timestep)
    for i in range(n): p.force(); mujoco.mj_step(m,d); Fs.append(p.f/N)
    up=d.xpos[1][1]-y0; 
    return (up,max(Fs),np.degrees(np.arccos(min(1,d.xmat[1][0])))) if full else up>STEP*.7-kw.get('lift0',0)
if __name__=="__main__":
    print("as built, flank upright with a 1.4 mm cut corner; ring lifted by hand first by:",flush=True)
    for l in(0,1,1.6,2,2.4,3): print("  %.1f mm |"%l," | ".join("mu %.1f %s"%(mu,"lifts" if lifts(90,"same",mu,chamfer=True,lift0=l) else "stops") for mu in(.05,.3,.5)),flush=True)
    for hold in("same","other"):
        for a in(25,30,35,40,45,55,65):
            r=lifts(a,hold,.1,full=True); print("ring held at the %s edge, flank %d: critical %.2f (rule %.2f)"%(hold,a,critical(lambda mu:lifts(a,hold,mu),lo=.03,hi=1.2,steps=6),math.tan(math.radians((90-a)/2))),"at 0.1: up %.1f push %.1f lean %.1f"%r,"%.0fs"%(time.time()-t0),flush=True)
