# Scans levels and radius sums for the worst value of bound (3) in research/travel/frame_exact.md minus its target. Shows where the third case is needed.
import numpy as np
from scipy.special import ellipe
q=np.linspace(0,np.pi/2,40001)
g=2*np.pi*(2/np.pi*ellipe(np.cos(q)**2)-np.sin(q)); dq=q[1]
def cum(f): return np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2)*dq])
G=cum(g); H=cum(4*np.cos(q)*g)
Gf=lambda x:np.interp(x,q,G); Hf=lambda x:np.interp(x,q,H)
T=2*G[-1]; print("V",1+T/(4*np.pi)); 
worst=9;neg=[]
for tau in np.linspace(.001,np.pi/2,1500):
  for l in np.linspace(2*tau,np.pi,400):
    m=np.floor(l/tau+1e-12); rem=max(l-m*tau,0)
    val=m*Gf(tau)+Gf(rem)+H[-1]-Hf(l/2)-T
    if val<worst: worst=val;arg=(tau,l)
    if val<0: neg.append((tau,l-2*tau))
neg=np.array(neg)
print("min of (3) minus target",worst,arg, "needs case 3 on tau in",neg[:,0].min(),neg[:,0].max(),"max y",neg[:,1].max())
print("single charge surplus N(0)",H[-1]-T)
print("case3 margin g(.02)-4g(.85)",np.interp(.02,q,g)-4*np.interp(.85,q,g))
