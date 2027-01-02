# Caged Bird: a cage with three collars on three turning posts. Sizes from birdcage-mesh.js. z = 0 is the upper face of the base.
# Each post: a core, a lane straight up at heading 0 and a level groove all round at every level in `ring`.
import sys
from heart import Parts
from lib import *
import math,time
t0=time.time(); C=.35; AT=[90,210,330]; FAR,R,CORE,PITCH,PIN,FIRST=48,17,13.8,12.5,5.5,9.2; LV=5; H=FIRST+(LV-1)*PITCH+PIN/2+6.5; G45=2**.5
def xy(k): a=math.radians(AT[k]); return FAR*math.cos(a),FAR*math.sin(a)
def postparts(P,c,rings):
    half=PIN/2+c; out=f'<geom type="cylinder" size="{CORE} {H/2}" pos="0 0 {H/2}" density="{RHO}"/>'; lane=math.degrees(math.asin(half/CORE))
    cuts=[0]+[z for k in rings for z in(FIRST+k*PITCH-PIN/2-c*G45,FIRST+k*PITCH+PIN/2+c)]+[H]; n=40
    for j in range(0,len(cuts),2):
        z0,z1=cuts[j],cuts[j+1]
        for i in range(n):
            a0,a1=lane+(360-2*lane)*i/n,lane+(360-2*lane)*(i+1)/n
            if z1-z0>R-CORE: out+=P.sector([(CORE-.3,z0),(R,z0),(R,z1-(R-CORE) if z1<H else z1),(CORE,z1),(CORE-.3,z1)],a0,a1)
    return out
def cageparts(P,c,guide=32,span=52,mass=60,gt=.8,rt=0):
    ri=R+c+.03; ro=ri+3.7; out=''
    for k in range(3):
        x,y=xy(k); s=''
        for i in range(36): s+=P.sector([(ri+.65,0),(ro,0),(ro,6),(ri+.8*(rt>0),6),(ri,6-rt),(ri,.8)],AT[k]+10*i,AT[k]+10*i+10,more='density="1e-7"')
        for i in range(12):
            b=AT[k]+180-span+2*span*i/12; s+=P.sector([(ri+.65,0),(ro,0),(ro,guide),(ri+.8,guide),(ri,guide-gt),(ri,.8)],b,b+2*span/12,more='density="1e-7"')
        t=math.radians(AT[k]); u=(math.cos(t),math.sin(t)); n=(-u[1],u[0]); w=PIN/2; tip=CORE+c; pts=[]
        for q in(-w,-w+1.1,w-1.1,w): # the long corners are cut 1.1 mm at 65 degrees
            e=2.36 if abs(q)>w-.5 else 0
            for r,z in((tip,FIRST-w+e),(tip,FIRST+w-e),(ro-.3,FIRST+w-e),(ro-.3,max(0,FIRST-w-(ro-.3-tip))+e)): pts.append((u[0]*r+n[0]*q,u[1]*r+n[1]*q,z))
        s+=P.hull(pts,'density="1e-7"')
        # every piece of this collar is moved to its post by shifting the points
        out+=s.replace('<geom ',f'<geom pos="{x} {y} 0" ')
    return out+f'<geom type="cylinder" size="27 20" pos="0 0 30" mass="{mass}" contype="0" conaffinity="0"/>'
def scene(level=1,loose=False,c=C,guide=32,span=52,rings=(1,2,3),mass=60,dt=1e-4,stem=9,gt=.8,rt=0,cap=12.5,head=0):
    P=Parts(); w=b=''
    for k in range(3):
        x,y=xy(k); pc=postparts(P,c,rings)
        if not loose: w+=f'<body pos="{x} {y} 0" euler="0 0 {AT[k]}">{pc}</body>'
        else:
            pc+=f'<geom type="cylinder" size="{stem} 4" pos="0 0 -4" density="{RHO}"/><geom type="cylinder" size="12.5 2.25" pos="0 0 {-8-2.25}" density="{RHO}"/>'
            b+=f'<body name="p{k}" pos="{x} {y} 0.01" euler="0 0 {AT[k]+40}"><freejoint/>{pc}</body>'
            # the hole in the base: 7.5 mm deep, stem gap c, cap 0.5 mm below it
            for i in range(36): w+=P.sector([(stem+c,-7.5),(22,-7.5),(22,0),(stem+c,0)],10*i,10*i+10).replace('<geom ',f'<geom pos="{x} {y} 0" ')
    b+=free("cage",cageparts(P,c,guide,span,mass,gt,rt),pos=(0,0,level*PITCH-C*G45+.02+.3))
    return build(w,b,dt=dt,extra='<asset>'+''.join(P.mesh)+'</asset>')
def ease(f,args=None): return f
def lift(sc,mu,at,way=(0,0,1),F=20,T=.16,v=100):
    m,d=sc; setmu(m,mu); mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d)
    for _ in range(int(.01/m.opt.timestep)): mujoco.mj_step(m,d)
    p=Push(m,d,"cage",at,way,fmax=F,v=v); b=p.b; z0=d.xpos[b][2]; n=int(T/m.opt.timestep); Z=[];Fs=[]; tilt=0
    for i in range(n): p.force(); mujoco.mj_step(m,d); Z.append(d.xpos[b][2]-z0); Fs.append(p.f/N); tilt=max(tilt,math.degrees(math.acos(min(1,d.xmat[b][8]))))
    return Z[-1]>7,Z[-1],float(np.median(Fs[n//3:])),tilt
def twist(sc,mu,h,who=0,press=0,pair=False,F=20,T=.16,v=100,at=(0,0,40)):
    """Turn post `who` at its rim, height h. pair: two fingers, opposite. press: a hand pressing the cage down, N."""
    m,d=sc; setmu(m,mu); mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d); b=mujoco.mj_name2id(m,mujoco.mjtObj.mjOBJ_BODY,"p%d"%who); cg=mujoco.mj_name2id(m,mujoco.mjtObj.mjOBJ_BODY,"cage")
    J=np.zeros((3,m.nv)); J2=np.zeros((3,m.nv)); n=int(T/m.opt.timestep); g=0.;S=[];Fs=[]; rim=np.array([R,0,h]); rim=rim if who else np.array([0,R,h])
    wait=int(.01/m.opt.timestep); c=math.cos; 
    pts=[rim,np.array([-rim[0],-rim[1],h])] if pair else [rim]
    for i in range(n+wait):
        M=d.xmat[b].reshape(3,3); tot=np.zeros(m.nv); f=0
        if i>=wait:
            for j,pp in enumerate(pts):
                q=d.xpos[b]+M@pp; u=(M@pp)[:2]; u/=np.linalg.norm(u); w=np.array([-u[1],u[0],0]); mujoco.mj_jac(m,d,J,None,q,b); vel=J@d.qvel@w
                if j==0: g+=vel*m.opt.timestep; f=min(max(10*N*(v*(i-wait)*m.opt.timestep-g)+.01*N*(v-vel),0),F*N)
                tot+=J.T@(w*f)
        if press: mujoco.mj_jac(m,d,J2,None,d.xpos[cg]+np.array(at,float),cg); tot+=J2.T@np.array([0,0,-press*N])
        d.qfrc_applied[:]=tot; mujoco.mj_step(m,d)
        if i>=wait: S.append(g);Fs.append(f/N)
    q=n*3//4; return (S[-1]-S[q])/((n-q)*m.opt.timestep)>.5*v,S[-1],float(np.median(Fs[q:])),math.degrees(math.acos(min(1,d.xmat[b][8])))
if __name__=="__main__":
    sc=scene(); m,d=sc; setmu(m,.3); mujoco.mj_forward(m,d); print("geoms",m.ngeom,"start overlap",min([0]+[c.dist for c in d.contact]),[(c.geom[0],c.geom[1],round(c.dist,2),np.round(c.pos,1).tolist()) for c in d.contact if c.dist<-.05][:6],flush=True)
    top=(0,0,98)
    for name,at,way in (("top ring, straight up",top,(0,0,1)),("top ring, 20 degrees off",top,(math.sin(.35),0,math.cos(.35))),("one bar, 27 mm off the middle",(27,0,33),(0,0,1)),("one collar, 66 mm off",(0,-66 if 0 else 66,3),(0,0,1)),("between two collars, 45 mm off",(0,-45,3),(0,0,1))):
        r=lift(sc,.3,at,way); print(name,"| at 0.3: up %.1f, %.2f N, leans %.1f"%r[1:],"| critical %.2f"%critical(lambda mu:lift(sc,mu,at,way)[0],steps=4),"%.0fs"%(time.time()-t0),flush=True)
    sc=scene(loose=True,mass=60); m,d=sc; setmu(m,.3); mujoco.mj_forward(m,d); print("turning; overlap",min([0]+[c.dist for c in d.contact]),flush=True)
    for name,kw in (("one finger at the head",dict(h=H-3)),("one finger low, 35 mm",dict(h=35)),("finger and thumb",dict(h=H-3,pair=True)),("finger and thumb, hand leaning 5 N on the cage",dict(h=H-3,pair=True,press=5))):
        r=twist(sc,.3,**kw); print(name,"| at 0.3: went %.1f mm, %.2f N, post leans %.1f"%r[1:],"| critical %.2f"%critical(lambda mu:twist(sc,mu,**kw)[0],steps=4),"%.0fs"%(time.time()-t0),flush=True)
