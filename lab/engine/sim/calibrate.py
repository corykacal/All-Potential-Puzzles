import sys,time
from lib import *
t0=time.time()
def drawer(L,W,e,mass=10,F=20,g=.35,H=12,dt=2e-5):
    wall=box(-200,200,W/2+g,W/2+g+10,-H,H)+box(-200,200,-W/2-g-10,-W/2-g,-H,H)+box(-200,200,-W,W,-H/2-10,-H/2)
    m,d=build(wall,free("b",box(-L/2,L/2,-W/2,W/2,-H/2,H/2,f'mass="{mass}"')),dt=dt)
    p=Push(m,d,"b",(-L/2,e,0),(1,0,0),fmax=F); return lambda mu: run(m,d,p,.1,mu=mu)
print("drawer: L W e mass push | formula L/2e | measured",flush=True)
for L,W,e,mass,F in [(16,16,16,5,2),(16,16,16,5,20),(16,16,10,10,5),(30,16,30,10,5),(30,30,50,10,20),(60,20,50,20,20),(60,20,100,20,5)]:
    r=drawer(L,W,e,mass,F); c=critical(lambda mu: r(mu)[0]>5,steps=7)
    print(L,W,e,mass,F,"| %.3f | %.3f"%(L/2/e,c),"%.0fs"%(time.time()-t0),flush=True)
# Captive foot: a round or square foot under a lip with air a above it, a neck and a handle. Pushed at height h above the middle of the foot.
def foot(L,h,a=.4,t=2.4,mass=3,F=10,disc=False,slot=4.5):
    w=box(-200,200,-40,40,-10,0)
    w+=box(-200,200,slot,40,t+a,t+a+3)+box(-200,200,-40,-slot,t+a,t+a+3)
    g=f'<geom type="cylinder" size="{L/2} {t/2}" pos="0 0 {t/2}" mass="{mass}"/>' if disc else box(-L/2,L/2,-L/2,L/2,0,t,f'mass="{mass}"')
    m,d=build(w,free("b",g)); p=Push(m,d,"b",(0,0,t/2+h),(1,0,0),fmax=F); return lambda mu: run(m,d,p,.1,mu=mu)
print("captive foot: length, height of the push | formula L/2h | square foot | round foot",flush=True)
for L,h in [(17.7,8),(17.7,12),(17.7,16),(17.7,24),(9.2,25)]:
    a=critical(lambda mu: foot(L,h)(mu)[0]>5,steps=6) if 0 else None
    r=foot(L,h); a=critical(lambda mu:r(mu)[0]>5,steps=7); q=foot(L,h,disc=True); b=critical(lambda mu:q(mu)[0]>5,steps=7)
    print(L,h,"| %.3f | %.3f | %.3f"%(L/2/h,a,b),"%.0fs"%(time.time()-t0),flush=True)
# Ramp: a wedge on a frictionless rail pushes a follower up its guide. Guide length Lg, gap .35, ramp contact `below` mm under the guide.
def ramp(a,Lg=20,below=1,F=10,w=10,g=.35):
    import math
    rise=6; tip=1.0; s=math.sin(math.radians(a)); c=math.cos(math.radians(a))
    guide=box(w/2+g,w/2+g+10,-10,10,0,Lg)+box(-w/2-g-10,-w/2-g,-10,10,0,Lg)+box(-20,20,6,16,0,Lg)+box(-20,20,-16,-6,0,Lg)
    # follower: a bar with a round tip (cylinder across), tip centre at z=-below
    fol=free("f",box(-w/2,w/2,-5,5,-below+.5,Lg+4,'mass="5" contype="3" conaffinity="3"')+f'<geom type="cylinder" size="{tip} 4" pos="{-w/2+tip} 0 {-below}" euler="90 0 0" mass="0.1" contype="3" conaffinity="3"/>')
    # wedge surface passes just under the tip: a rotated plate whose top is the ramp, falling towards +x
    px,pz=-w/2+tip-s*(-tip)*0, -below
    # top plane normal (sin a,0,cos a): contact point = tip centre - tip*(s,0,c)
    nx,nz=s,c; cx,cz=px-nx*(tip+.05),pz-nz*(tip+.05); th=4; ux,uz=c,-s
    L=rise/s/2+3; ox,oz=cx-ux*(L-1.5)-nx*th/2, cz-uz*(L-1.5)-nz*th/2
    wed=f'<body name="w" pos="0 0 0"><joint type="slide" axis="1 0 0"/><geom type="box" pos="{ox} 0 {oz}" euler="0 {a} 0" size="{L} 5 {th/2}" mass="20" contype="2" conaffinity="2"/></body>'
    m,d=build(guide,fol+wed); p=Push(m,d,"w",(0,0,0),(1,0,0),fmax=F)
    def f(mu):
        setmu(m,mu); mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d); z0=None; p.start=None
        for i in range(int(.06/m.opt.timestep)):
            p.force(); mujoco.mj_step(m,d)
        b=mujoco.mj_name2id(m,mujoco.mjtObj.mjOBJ_BODY,"f"); return float(d.xpos[b][2])
    return f
print("ramp: angle, tip this far under a 20 mm guide | formula tan((90-a)/2) | measured",flush=True)
for a,be in [(30,1.5),(45,1.5),(60,1.5),(45,6),(45,12),(35,6)]:
    f=ramp(a,below=be); c=critical(lambda mu:f(mu)>2,lo=.03,steps=7); print(a,be,"| %.3f | %.3f"%(np.tan(np.radians((90-a)/2)),c),"%.0fs"%(time.time()-t0),flush=True)
