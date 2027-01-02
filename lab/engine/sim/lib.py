# Small helper round MuJoCo. Units: mm, g, s. So 1 N = 1e6 force units.
import mujoco, numpy as np
N=1e6; G=9810.; RHO=1.24e-3*0.5   # PLA, printed with walls and sparse filling: about half full
def build(world,bodies,dt=2e-5,imp=0.99,impratio=50,tc=20,gravity=(0,0,-G),extra=""):
    xml=f'''<mujoco><compiler angle="degree" inertiafromgeom="auto"/>
<option timestep="{dt}" gravity="{gravity[0]} {gravity[1]} {gravity[2]}" cone="elliptic" impratio="{impratio}" integrator="implicitfast" solver="Newton" tolerance="1e-12" iterations="100" ls_iterations="50"><flag multiccd="enable"/></option>
<default><geom solref="{tc*dt} 1" solimp="{imp} {imp} 0.01" condim="3" density="{RHO}"/></default>
{extra}<worldbody>{world}{bodies}</worldbody></mujoco>'''
    m=mujoco.MjModel.from_xml_string(xml); return m,mujoco.MjData(m)
def box(x0,x1,y0,y1,z0,z1,more=""):
    return f'<geom type="box" pos="{(x0+x1)/2} {(y0+y1)/2} {(z0+z1)/2}" size="{(x1-x0)/2} {(y1-y0)/2} {(z1-z0)/2}" {more}/>'
def free(name,inner,pos=(0,0,0),euler=(0,0,0)):
    return f'<body name="{name}" pos="{pos[0]} {pos[1]} {pos[2]}" euler="{euler[0]} {euler[1]} {euler[2]}"><freejoint/>{inner}</body>'
class Push:
    """A finger: a spring of k N/mm that follows a target moving at speed v, at most fmax N, pushing one point of a body in a fixed direction."""
    def __init__(s,m,d,body,point,way,v=100.,k=20.,fmax=20.,damp=.02):
        s.m,s.d=m,d; s.b=mujoco.mj_name2id(m,mujoco.mjtObj.mjOBJ_BODY,body); s.p=np.array(point,float); s.w=np.array(way,float)/np.linalg.norm(way)
        s.v,s.k,s.fmax,s.c=v,k*N,fmax*N,damp*N; s.q=np.zeros(m.nv); s.start=None; s.f=0; s.jac=np.zeros((3,m.nv))
    def at(s): return s.d.xpos[s.b]+s.d.xmat[s.b].reshape(3,3)@s.p
    def force(s):
        P=s.at(); mujoco.mj_jac(s.m,s.d,s.jac,None,P,s.b); vel=s.jac@s.d.qvel; x=P@s.w
        if s.start is None: s.start=x; s.t0=s.d.time
        s.f=min(max(s.k*(s.start+s.v*(s.d.time-s.t0)-x)+s.c*(s.v-vel@s.w),0),s.fmax); s.d.qfrc_applied[:]=s.jac.T@(s.w*s.f); return s.f
def setmu(m,mu): m.geom_friction[:,0]=mu; m.geom_friction[:,1:]=0
def run(m,d,push,T,settle=.01,track=None,mu=None):
    """Returns how far the tracked body moved along the push, and the middle and largest push over the second half."""
    if mu is not None: setmu(m,mu)
    mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d)
    n=int(settle/m.opt.timestep)
    for _ in range(n): mujoco.mj_step(m,d)
    b=push.b if track is None else track; x0=d.xpos[b].copy(); F=[]; n=int(T/m.opt.timestep); push.start=None
    for i in range(n):
        F.append(push.force()); mujoco.mj_step(m,d)
    F=np.array(F)/N; h=F[len(F)//2:]
    return float((d.xpos[b]-x0)@push.w),float(np.median(h)),float(h.max())
def critical(f,lo=.05,hi=1.6,steps=8):
    """f(mu) is True when it still moves."""
    if not f(lo): return lo
    if f(hi): return hi
    for _ in range(steps):
        mid=(lo+hi)/2
        if f(mid): lo=mid
        else: hi=mid
    return (lo+hi)/2
