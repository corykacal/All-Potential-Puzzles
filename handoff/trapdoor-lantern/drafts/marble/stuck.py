import sys; sys.path.insert(0,'/home/user/work/lantern/final/marble')
import marble as mb, numpy as np, math
from journey import ST,L
M=mb.parts(); q=ST[-1][0]; ex=mb.bearing(L['exit'])
def contacts(c,R):
    o=[]
    for b in range(12):
        a=math.radians(q[b]) if mb.KIND[b]==1 else 0; l=np.array([math.cos(a)*c[0]+math.sin(a)*c[1],-math.sin(a)*c[0]+math.cos(a)*c[1],c[2]-(q[b] if mb.KIND[b]==2 else 0)])
        seen=[]
        for i in range(M[2][b],M[2][b+1]):
            bx=M[1][i]
            if np.linalg.norm(np.maximum(0,np.maximum(bx[:3]-l,l-bx[3:])))>R+.02: continue
            p=np.array(mb.closest(M[0][i],*l)); d=np.linalg.norm(p-l)
            if d<R+.005 and not any(np.linalg.norm(p-s)<.5 for s in seen): seen.append(p); o.append((mb.PARTS[b],(p-l).round(2).tolist()))
    return o
for R,mu,t,to in [(7.8,.2,10,135),(7.8,.35,10,180),(8.,.5,10,225),(8.,.5,10,135),(8.,.2,10,225),(8.,.35,20,90)]+[(8.,.35,10,135),(8.,.35,10,225)]:
  for off in (0,.3):
    x0=mb.polar(16.4,ex,10+off); S,_,_=mb.run(M,q,[],x0,R=R,mu=mu,tilt=t,toward=ex+to,tend=5,still=.3)
    c=S[-1,1:4]; print(R,mu,t,to,'t',round(S[-1,0],2),'end',c.round(2),'speed',round(S[-1,4],2),contacts(c,R))
