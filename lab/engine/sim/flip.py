# Broken Heart: turn one half of the hub, with its five slices, over about the y axis. The other half is held still.
import sys
from heart import *
def hubhalf(P,more=""):
    out=''; n=18; F=.15
    for k in range(n):
        b0,b1=180*k/n,180*(k+1)/n; i0=F if k==0 else 0; i1=F if k==n-1 else 0
        for s in(1,-1): out+=P.sector([(HOOK,s*WIDE),(HOOK+WIDE-NECK,s*NECK),(COLLAR,s*NECK),(COLLAR,s*HALF),(HOOK,s*HALF)],b0,b1,i0,i1,more=more)
    arc=lambda r,ys:[(x*math.sqrt(max(0,r*r-y*y)),y) for y in ys for x in(1,-1)]
    for s in(1,-1):
        z=lambda pts,a,b:[(x,y,h) for x,y in pts for h in(s*a,s*b)]
        out+=P.hull(z(arc(HOOK+.2,[F,4,7,10,11.5,HOOK+.2]),WIDE,HALF),more)+P.hull(z(arc(16,[F,5,9,12,14.5,16]),HALF,11),more)          # plate over the core, ball
        out+=P.hull([(s*x,y,h) for x,y in((5.6,F),(5.6,6.2),(CORE,F),(7.9,3.1),(5.8,6.2)) for h in(-WIDE,WIDE)],more)                 # core beside the axle
    out+=P.hull([(x,y,h) for x,y in arc(CORE,[6,7.3,CORE]) for h in(-WIDE,WIDE)],more)
    for k in range(24): # the bore of the axle, round the y axis
        a=[2*math.pi*(k+j)/24 for j in(0,1)]
        for poly in([(F,3.2),(1.75,3.2),(3.45,4.9),(3.45,5.5),(F,5.5)],[(3.4,4.9),(6,4.9),(6,5.5),(3.4,5.5)]): out+=P.hull([(r*math.cos(t),y,r*math.sin(t)) for t in a for y,r in poly],more)
    return out
def flipscene(c=C,dt=1e-4):
    P=Parts(); q=Parts(); w='<body euler="0 0 180">'+hubhalf(P)+'</body>'
    ax='<geom type="cylinder" size="3 4.6" euler="90 0 0"/>'; ring=lambda r,y:[(r*math.cos(i*math.pi/16),y,r*math.sin(i*math.pi/16)) for i in range(32)]
    for s in(1,-1): ax+=P.hull(ring(3,s*1.7)+ring(4.7,s*3.4)+ring(4.7,s*4.6))
    b=free("hub",hubhalf(P)); h=0
    for k,x in enumerate(W):
        if h<6: b+=free("s%d"%k,piece(P,h,x,c))
        else: w+=piece(P,h,x,c)
        h+=x
    return build(w+ax,b,dt=dt,extra='<asset>'+''.join(P.mesh)+'</asset>')
def flip(sc,mu,k=0,r=40,off=15,squeeze=5,F=20,T=.15,v=200,drag=None):
    """A finger pushes slice k down at the rim, r from the y axis and off from the cut; a hand squeezes the two halves together across the cut."""
    m,d=sc; setmu(m,mu); mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d); ID=lambda s:mujoco.mj_name2id(m,mujoco.mjtObj.mjOBJ_BODY,s); b=ID("s%d"%k); hb=ID("hub"); q2=ID("s2"); J=np.zeros((3,m.nv)); n=int(T/m.opt.timestep); g=0;S=[];Fs=[];cock=0; p=np.array([r,off,7.])
    for i in range(n):
        M=d.xmat[b].reshape(3,3); q=d.xpos[b]+M@p; w=-M[:,2]; mujoco.mj_jac(m,d,J,None,q,b); vel=J@d.qvel@w; g+=vel*m.opt.timestep; f=min(max(10*N*(v*d.time-g)+.01*N*(v-vel),0),F*N); tot=J.T@(w*f)
        M2=d.xmat[q2].reshape(3,3); mujoco.mj_jac(m,d,J,None,d.xpos[q2]+M2@np.array([0,42.,0]),q2); tot+=J.T@np.array([0,-squeeze*N,0]); d.qfrc_applied[:]=tot; mujoco.mj_step(m,d); S.append(g);Fs.append(f/N)
        rel=d.xmat[hb].reshape(3,3).T@M; cock=max(cock,math.degrees(math.acos(min(1,rel[2,2]))))
    a=math.degrees(math.acos(max(-1,min(1,d.xmat[hb][8])))); h=n*3//4; return (S[-1]-S[h])/((n-h)*m.opt.timestep)>.5*v,float(np.median(Fs[h:])),a,cock
if __name__=="__main__":
    sc=flipscene(); mujoco.mj_forward(*sc); print("FLIP geoms",sc[0].ngeom,"overlap %.3f"%min([0]+[c.dist for c in sc[1].contact]),[(sc[0].body(sc[0].geom_bodyid[c.geom[0]]).name,sc[0].body(sc[0].geom_bodyid[c.geom[1]]).name,np.round(c.pos,1).tolist()) for c in sc[1].contact if c.dist<-.02][:5],flush=True)
    for s in(0,5,15):
        for mu in(.3,.5,.6): r=flip(sc,mu,squeeze=s); print("squeeze %d N, mu %.1f"%(s,mu),"flips" if r[0] else "JAMS","push %.2f N, turned %.0f deg, slice leans %.1f in the hub"%r[1:],"%.0fs"%(time.time()-t0),flush=True)
    for name,kw in (("finger 30 mm from the cut",dict(k=1,r=30,off=30)),("finger close to the axle line, 20 mm",dict(k=1,r=20,off=36))):
        for mu in(.5,.6): r=flip(sc,mu,**kw); print(name,"mu %.1f"%mu,"flips" if r[0] else "JAMS","push %.2f N, turned %.0f, slice leans %.1f"%r[1:],"%.0fs"%(time.time()-t0),flush=True)
