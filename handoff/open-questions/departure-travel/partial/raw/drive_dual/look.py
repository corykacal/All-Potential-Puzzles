import sys; sys.path.insert(0,'/root/work/drive_opt')
import numpy as np
from fd import *
mu=np.array([.77633,.22367])
p=np.load('/root/work/drive_opt/fd_2.npy')
def info(p):
    N1,N2=p.shape
    dx=np.roll(p,-1,0)-p+cw/N1; dx-=np.round(dx)
    dy=np.roll(p,-1,1)-p+cg/N2; dy-=np.round(dy)
    n=np.round(dx.sum(0)-cw).astype(int); m=np.round(dy.sum(1)-cg).astype(int)
    curl=dx+np.roll(dy,-1,0)-np.roll(dx,-1,1)-dy
    v=np.round(curl).astype(int); I=np.argwhere(v!=0)
    return n,m,[(i/N1,j/N2,v[i,j]) for i,j in I],dx.mean()*N1-cw,dy.mean()*N2-cg
n,m,v,a,b=info(p); print(n);print(m);print(v);print(a,b)
q=p
for u in range(2):
    q=up(q,*q.shape); d=setup(*q.shape); q,E=opt(q,d,mu,3000); print(q.shape,E,E@mu,info(q)[2:],flush=True)
np.save('fd2_fine.npy',q)
