# Gimbal Lock. Which flag angles pass a keyhole, by ring size. Run: python gimbal_lock_keyhole.py
# Does an axle flag pass / get blocked by the keyhole lips as the ring swings through its parent's plane?
import numpy as np
def run(rho, flag=5.5, half=1.6, hub=2.5, gap=0.45, H=8.5, chan=2.95, pocket=5.95, depth=3.85, play=0.0):
    # key cross-section points (a along x, b along z'), radial s
    pts=[]
    for a in np.linspace(-hub,hub,15):
        for b in np.linspace(-hub,hub,15):
            if a*a+b*b<=hub*hub: pts.append((a,b,0))
    for a in np.linspace(0,flag,23):
        for b in np.linspace(-half,half,9): pts.append((a,b,1))
    pts=np.array(pts); S=np.linspace(0.45,3.4,6)
    th=np.radians(np.linspace(0,35,141))
    def passes(psi,wide):  # entering from above; psi = flag direction, 0 = +x side
        c,s=np.cos(psi),np.sin(psi); a=np.where(pts[:,2]>0,pts[:,0]*c-pts[:,1]*s,pts[:,0]); b=np.where(pts[:,2]>0,pts[:,0]*s+pts[:,1]*c,pts[:,1])
        worst=0
        for t in th:
            for sr in S:
                y=(rho+sr)*np.cos(t)-b*np.sin(t); z=(rho+sr)*np.sin(t)+b*np.cos(t); x=a+play
                r=np.sqrt(x*x+y*y+z*z)
                inwall=(r>=rho+gap)&(np.abs(z)<=H)&(y>0)
                cut=(np.abs(x)<=chan)|(x*x+z*z<=pocket**2)
                if wide: cut|=(x>=0)&(x<=pocket)&(z>=0)
                cut&=(r<=rho+depth)
                hit=inwall&~cut
                if hit.any(): # depth of overlap beyond the channel edge, sideways
                    worst=max(worst,float((np.minimum(np.abs(x[hit])-chan, H+0*x[hit]-np.abs(z[hit])+0.0)).max()))
        return worst
    for wide in (False,True):
        ok=[d for d in range(0,360,3) if passes(np.radians(d),wide)<0.02]
        blk=passes(0.0,wide)
        # summarise allowed windows
        runs=[];
        for d in ok:
            if runs and d-runs[-1][1]==3: runs[-1][1]=d
            else: runs.append([d,d])
        print(f"  rho {rho}: {'wide right side' if wide else 'narrow slot'}: passes for flag angles {runs}; sideways overlap when flag points right {blk:.2f} mm")
for rho in (31,41,51): run(rho)
print('with 0.4 mm sideways play toward the slot:'); run(31,play=-0.4)
