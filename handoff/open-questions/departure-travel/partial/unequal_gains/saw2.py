# Follows the torn minimum while the weight of the second direction decreases. Crossing with the linear value near 0.107. Needs lev2.py. Exploratory, floating point.
from lev2 import *
import sys
M=int(sys.argv[1]); N1=12*M; sh=17; dirs=setupM(N1,M,sh); c2=dirs[1][3]; i=np.arange(N1)
def st(z):
    p=np.zeros((N1,M))
    for k in range(M): p[:,(-k)%M]=-cw*z*(((i-k*sh)%N1)/N1)-k*c2
    return p
seeds=[st(.5),st(.7)]
for m2 in (.2239,.2,.18,.16,.14,.12,.1,.08,.06):
    mu=np.array([1-m2,m2]);L=linear(N1,M,sh)@mu;r=[]
    for s in seeds:
        q,E=opt(s,dirs,mu,2500); r.append((mu@E,tuple(np.round(E,3)),q))
    r.sort(key=lambda o:o[0]); seeds=[r[0][2],st(.5)]
    print(m2,'lin',round(L.min(),4),'nonlin',round(r[0][0],4),r[0][1],flush=True)
np.save('sawmin.npy',r[0][2])
