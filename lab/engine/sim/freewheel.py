# Freewheel: 12 pegs in a closed lane (rounded square), pushed by one peg. Each peg is a disc foot that slides flat; one finger pushes one peg along the lane.
# Flat model: no lean (the lean of the pushed peg is measured on its own by foot()). Sizes from freewheel-mesh.js: pitch 18, foot radius 8.85, lane half width 9.2, corner radius 25.2.
import sys,time
from lib import *
import math
t0=time.time(); P=18; FR=P/2-.15; GR=FR+.35; r=1.4*P
def geometry():
    def quarter(s):
        ee=s-r; arc=r*math.pi/2; L=2*ee+arc
        def at(u):
            if u<=ee: return (u,s)
            if u>=ee+arc: return (s,s-r-(u-ee-arc))
            return (ee+r*math.sin((u-ee)/r),ee+r*math.cos((u-ee)/r))
        return L,at
    def turn(p,k):
        x,y=p
        for _ in range(k%4): x,y=y,-x
        return x,y
    def whole(s):
        L,at=quarter(s)
        return lambda u:(turn(at(u-math.floor(u/L)*L),math.floor(u/L)))
    def nxt(at,u,d):
        p=at(u); lo,hi=u+.8*d,u+1.6*d
        for _ in range(50):
            m=(lo+hi)/2; q=at(m)
            if math.hypot(q[0]-p[0],q[1]-p[1])<d: lo=m
            else: hi=m
        return lo
    lo,hi=max(r,P)+.01,3*P
    for _ in range(50):
        s=(lo+hi)/2; at=whole(s); u=0
        for k in range(3): u=nxt(at,u,P)
        if u>quarter(s)[0]: lo=s
        else: hi=s
    return s,quarter(s)[0],whole(s),nxt(whole(s),0,P)
s,QL,at,u1=geometry(); stops=[0,u1,QL-u1]
def scene(dt=4e-5,mass=3.0,arcn=10):
    w='<geom type="plane" size="200 200 1" pos="0 0 0"/>'; ee=s-r; H=3
    def wall(p,q,out): # a wall whose face runs from p to q; the solid lies on the side `out`
        (x0,y0),(x1,y1)=p,q; L=math.hypot(x1-x0,y1-y0); ang=math.degrees(math.atan2(y1-y0,x1-x0)); nx,ny=out; cx,cy=(x0+x1)/2+nx*3,(y0+y1)/2+ny*3
        return f'<geom type="box" pos="{cx} {cy} {H/2}" euler="0 0 {ang}" size="{L/2+.3} 3 {H/2}"/>'
    for k in range(4):
        rot=lambda p,k=k:(lambda x,y:[(x,y),(y,-x),(-x,-y),(-y,x)][k])(*p)
        w+=wall(rot((-ee,s+GR)),rot((ee,s+GR)),rot((0,1)))+wall(rot((-ee,s-GR)),rot((ee,s-GR)),rot((0,-1)))
        for i in range(arcn):
            a0,a1=[math.pi/2*(i+j)/arcn for j in(0,1)]; am=(a0+a1)/2; R=(r+GR)/math.cos((a1-a0)/2)
            w+=wall(rot((ee+R*math.sin(a0),ee+R*math.cos(a0))),rot((ee+R*math.sin(a1),ee+R*math.cos(a1))),rot((math.sin(am),math.cos(am))))
        w+=f'<geom type="cylinder" size="{r-GR} {H/2}" pos="{rot((ee,ee))[0]} {rot((ee,ee))[1]} {H/2}"/>'
    b=''
    for i in range(12):
        x,y=at((i//3)*QL+stops[i%3]); b+=f'<body name="p{i}" pos="{x} {y} 1.2"><joint type="slide" axis="1 0 0"/><joint type="slide" axis="0 1 0"/><joint type="hinge" axis="0 0 1"/><geom type="cylinder" size="{FR} 1.2" mass="{mass}"/></body>'
    # the pegs cannot lift or lean here, so their weight rubs as a joint friction set in run
    return build(w,b,dt=dt,gravity=(0,0,0))
def push(mu,who=0,F=20,T=.25,v=60,press=0,weight=3.0,sc=None):
    m,d=sc; setmu(m,mu); nv=m.nv; m.dof_frictionloss[:]=0
    for i in range(12): m.dof_frictionloss[3*i:3*i+2]=mu*(weight*G+(press*N if i==who else 0))*.8; m.dof_frictionloss[3*i+2]=mu*weight*G*.67*FR
    mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d); b=who+1; gone=0; Fs=[]; n=int(T/m.opt.timestep); S=[]; q=None; u0=None
    def along(p): # position along the lane and its direction
        us=np.linspace(0,4*QL,1600,endpoint=False); return None
    k=5*N; c=.01*N; tgt=0
    import bisect
    U=np.linspace(0,4*QL,4000,endpoint=False); PTS=np.array([at(u) for u in U]); idx=int(np.argmin(((PTS-d.xpos[b][:2])**2).sum(1))); tot=0.; last=idx
    for i in range(n):
        near=np.arange(last-8,last+9)%4000; j=near[np.argmin(((PTS[near]-d.xpos[b][:2])**2).sum(1))]; dj=(j-last+2000)%4000-2000; tot+=dj*4*QL/4000; last=j
        w=PTS[(j+4)%4000]-PTS[(j-4)%4000]; w/=np.linalg.norm(w); vel=d.qvel[3*who:3*who+2]@w; f=min(max(k*(v*d.time-tot)+c*(v-vel),0),F*N); d.qfrc_applied[:]=0; d.qfrc_applied[3*who:3*who+2]=w*f; mujoco.mj_step(m,d); Fs.append(f/N); S.append(tot)
    h=n//3; return (S[-1]-S[h])/((n-h)*m.opt.timestep)>.5*v,float(np.median(Fs[h:])),float(np.percentile(Fs[h:],95)),S[-1]
if __name__=="__main__":
    sc=scene(); print("half side %.2f, slack in the ring %.2f mm"%(s,12*(P-2*FR)),flush=True)
    for press in(0,1):
        for mu in(.2,.3,.4,.5,.6): print("press %d N, friction %.1f"%(press,mu),"| turns %s, middle push %.2f N, high %.2f N, went %.1f mm"%push(mu,press=press,sc=sc),"%.0fs"%(time.time()-t0),flush=True)
