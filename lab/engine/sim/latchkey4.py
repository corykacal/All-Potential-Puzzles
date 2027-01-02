# Finger and thumb on the ring: they push, press towards the plate (or pull away from it) and can hold the key upright with a moment of at most M.
import sys
from latchkey import *
def pinch(way,state,walls,mu,M,press,F=10,T=.35,ring=RING,**kw):
    m,d=scene(way,state,walls,ring=ring,**kw); p=Push(m,d,"key",(0,0,ring),(1,0,0),fmax=F); setmu(m,mu); mujoco.mj_forward(m,d)
    n=int(T/m.opt.timestep); X=[];Fs=[]; s=-1 if state=="in" else 1; K=M/.05; Jp=np.zeros((3,m.nv)); Jr=np.zeros((3,m.nv))
    for i in range(n):
        p.force(); R=d.xmat[1].reshape(3,3); tilt=np.cross(R[:,2],[0,0,1]); w=R@d.qvel[3:6]; t=K*tilt-K*.002*np.array([w[0],w[1],0]); q=np.linalg.norm(t); t*=min(1,M/q) if q>0 else 1
        mujoco.mj_jac(m,d,Jp,Jr,p.at(),1); d.qfrc_applied[:]+=Jp.T@np.array([0,0,s*press*N])+Jr.T@(t*N); mujoco.mj_step(m,d); X.append(d.xpos[1][0]); Fs.append(p.f/N)
    q=n*3//4; return (X[-1]-X[q])/((n-q)*m.opt.timestep)>50,float(np.median(Fs[q:]))
if __name__=="__main__":
    print("critical friction with finger and thumb; columns: moment they can hold, N mm",flush=True)
    for press in(1,3):
        for k in(("along","in","both"),("across","in","both"),("along","out","both"),("across","out","frontover")):
            print("press %d N"%press,*k,"|"," | ".join("M%d %.2f"%(M,critical(lambda mu:pinch(*k,mu,M,press)[0],lo=.05,hi=1.2,steps=5)) for M in(5,10,20,40)),"%.0fs"%(time.time()-t0),flush=True)
