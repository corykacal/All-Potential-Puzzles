import sys; sys.path.insert(0,'/root/work/drive_opt')
import numpy as np,glob
from fd import *
from mlev import setupM
mu=np.array([.776,.224])
for f in sorted(glob.glob('/root/work/drive_opt/*.npy')):
    p=np.load(f)
    if 'ref' in f:
        N1,M=p.shape
        for sh in (17*N1//(12*M),):
            print(f[20:],p.shape,sh,energy(p,setupM(N1,M,sh),mu)[0], energy(p,setupM(N1,M,sh),mu)[0]@np.array([.78,.22]))
    elif p.shape[0]*24==p.shape[1]*17:
        e=energy(p,setup(*p.shape),mu)[0]; print(f[20:],p.shape,e,e@mu)
    else: print(f[20:],p.shape)
