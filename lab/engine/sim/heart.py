# Broken Heart: eight slices with a foot in the groove of the hub. Sizes from heart-mesh.js. The disc lies in z=0, the hub's axis is z.
# Curved parts are cut in sectors of 10 degrees or less; every piece is the hull of a cross-section (radius, height) at two angles.
import sys,time
from lib import *
import math
t0=time.time(); C=.35; CORE,HOOK,WIDE,NECK,COLLAR,HALF=8.5,12,5.5,3.2,22,7; SIDE=.15; W=[1,1,1,2,1,1,2,3]
class Parts:
    def __init__(s): s.mesh=[]; s.n=0
    def hull(s,pts,more=""):
        s.n+=1; s.mesh.append(f'<mesh name="h{s.n}" vertex="'+' '.join('%.5f %.5f %.5f'%tuple(p) for p in pts)+'"/>'); return f'<geom type="mesh" mesh="h{s.n}" {more}/>'
    def sector(s,poly,a0,a1,in0=0,in1=0,outward=False,more=""):
        """poly: [(r,z)], convex. in0, in1: the flat side faces are drawn in by this much. outward: the outer face is pushed out to touch the true circle."""
        pts=[]
        for a,i,sg in((a0,in0,1),(a1,in1,-1)):
            t=math.radians(a); u=(math.cos(t),math.sin(t)); n=(-u[1]*sg,u[0]*sg)
            for r,z in poly: q=math.sqrt(max(0,r*r-i*i)); pts.append((u[0]*q+n[0]*i,u[1]*q+n[1]*i,z))
        return s.hull(pts,more)
def hubside(P,a0,a1,step=10,more=""):
    out=''; n=round((a1-a0)/step)
    for k in range(n):
        b0,b1=a0+(a1-a0)*k/n,a0+(a1-a0)*(k+1)/n
        for s in(1,-1): out+=P.sector([(HOOK,s*WIDE),(HOOK+WIDE-NECK,s*NECK),(COLLAR,s*NECK),(COLLAR,s*HALF),(HOOK,s*HALF)],b0,b1,more=more)+P.sector([(4,s*WIDE),(HOOK+.3,s*WIDE),(HOOK+.3,s*HALF),(4,s*HALF)],b0,b1,more=more)
    return out
def piece(P,h,w,c=C,rout=42,step=10):
    cz=max(.15,c-.1); T,N_=WIDE-cz,NECK-cz; ra=HOOK-c; rb=ra+T-N_; ri=COLLAR+c+.1; out=''; n=round(30*w/step)
    for k in range(n):
        b0,b1=30*h+step*k,30*h+step*(k+1); i0=SIDE if k==0 else 0; i1=SIDE if k==n-1 else 0
        out+=P.sector([(CORE+c+.03,-T),(ra,-T),(rb,-N_),(rb,N_),(ra,T),(CORE+c+.03,T)],b0,b1,i0,i1)+P.sector([(ra,-N_),(COLLAR+1,-N_),(COLLAR+1,N_),(ra,N_)],b0,b1,i0,i1)+P.sector([(ri+.05,-HALF),(rout,-HALF),(rout,HALF),(ri+.05,HALF)],b0,b1,i0,i1)
    return out
def ringscene(c=C,only=None,dt=1e-4):
    P=Parts(); w=hubside(P,0,360)+f'<geom type="cylinder" size="{CORE} {WIDE}"/>'; b=''; h=0
    for k,x in enumerate(W):
        if only is None or k in only: b+=free("s%d"%k,piece(P,h,x,c))
        h+=x
    return build(w,b,dt=dt,extra='<asset>'+''.join(P.mesh)+'</asset>')
def start(k): return sum(W[:k])
def turn(sc,mu,k=3,r=42,z=0,press=0,squeeze=0,F=20,T=.12,v=150,inward=0):
    """Push slice k along the rim at radius r, height z. press: also down on its face. inward: share of the push that points at the hub. squeeze: a hand pinching another slice against the hub."""
    m,d=sc; setmu(m,mu); mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d); b=mujoco.mj_name2id(m,mujoco.mjtObj.mjOBJ_BODY,"s%d"%k); A=math.radians(30*(start(k)+W[k]/2)); p=np.array([r*math.cos(A),r*math.sin(A),z])
    J=np.zeros((3,m.nv)); n=int(T/m.opt.timestep); g=0.; Fs=[]; G0=[]; cock=0
    for i in range(n):
        R=d.xmat[b].reshape(3,3); q=d.xpos[b]+R@p; u=q[:2]/np.linalg.norm(q[:2]); w=np.array([-u[1],u[0],0]); mujoco.mj_jac(m,d,J,None,q,b); vel=J@d.qvel@w; g+=vel*m.opt.timestep
        f=min(max(10*N*(v*d.time-g)+.01*N*(v-vel),0),F*N); d.qfrc_applied[:]=J.T@(w*f-np.array([u[0],u[1],0])*f*inward-np.array([0,0,press*N])); mujoco.mj_step(m,d); Fs.append(f/N); G0.append(g); cock=max(cock,math.degrees(math.acos(min(1,d.xmat[b][8]))))
    q=n*3//4; return G0[-1]>.6*v*T,float(np.median(Fs[q:])),float(np.percentile(Fs[q:],95)),G0[-1],cock
if __name__=="__main__":
    sc=ringscene(); mujoco.mj_forward(*sc); print("geoms",sc[0].ngeom,"overlap %.3f"%min([0]+[c.dist for c in sc[1].contact]),flush=True)
    for name,kw in (("edge, along the rim",{}),("narrow slice, edge",dict(k=1)),("thumb on the flat face, pressing 2 N",dict(z=7,press=2,r=34)),("thumb on the flat face, pressing 6 N",dict(z=7,press=6,r=34)),("thumb near the hub, pressing 6 N",dict(z=7,press=6,r=25))):
        for mu in(.3,.5,.6,.8,1.1): r=turn(sc,mu,T=.09,**kw); print(name,"| mu",mu,"turns" if r[0] else "JAMS","push %.2f N (high %.2f), went %.1f mm, lean %.2f deg"%r[1:],"%.0fs"%(time.time()-t0),flush=True)
