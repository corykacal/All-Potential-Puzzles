from lr2 import *
def conf(pts,rel):
    names=sorted(pts,key=lambda k:pts[k][0]); n=len(names); ix={k:i for i,k in enumerate(names)}
    bs=sorted(v[1] for v in pts.values()); perm=[bs.index(pts[k][1]) for k in names]
    up=closure(n,[(ix[a],ix[b]) for a,b in rel]); P=[[bool(up[i]>>j&1) for j in range(n)] for i in range(n)]
    check_ip(n,P,[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)])
    return names,n,P,perm
pts=dict(m=(0,0),w=(-5,-2),u1=(1,-1),m1=(5,-3),v1=(10,-.5),w1=(4,-10),u2=(7,-4),x=(2,-9),v0=(4.5,3),s=(1.5,-3.5),t=(8,-3.2))
rel=[('w','u1'),('u1','v1'),('m1','v1'),('m','v0'),('x','v0'),('w1','u2'),('u2','t'),('s','t')]
names,n,P,perm=conf(pts,rel)
E=edges2(n,P,perm); print([(names[a],names[b]) for a,b in E if not P[a][b]])
print(acyclic(n,E)); r=fixedQ=None
from fx import fixedQ
o,c=fixedQ(n,P,perm); print([names[i] for i in o],{(names[a],names[b]):names[m] for (a,b),m in c.items()})
print('sigma',sigma(n,P,perm))
