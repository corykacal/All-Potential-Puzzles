# Comeback. Shared positions and weights. Run: imported by the two programs below
# COMEBACK: same slide puzzle on a wheel. Rank weight sets by how far the best impostor is from true balance.
import numpy as np, itertools, sys
from comeback_level import *
def scan(lay,N,wmax,sumax):
    C=cells(lay);P=perms(len(C));q=np.array([c[0] for c in C]);r=np.array([c[1] for c in C]);res=[]
    for W in itertools.combinations(range(1,wmax+1),N):
        if sum(W)>sumax: continue
        M=np.array((0,)+W)[P];X=M@q;Y=M@r;d=X*X+X*Y+Y*Y;k=int((d==0).sum())
        if k==0: continue
        nz=d[d>0]; m=int(nz.min()); res.append((k,-m,int((nz==m).sum()),sum(W),W))
    res.sort(); return C,P,res
if __name__=='__main__':
    C,P,res=scan((0,),6,12,48); u=[x for x in res if x[0]==2]
    print('one lay-by, six weights from 1..12: sets',len(res),'with exactly one mirror pair of balanced positions:',len(u))
    u.sort(key=lambda x:(x[1],x[2],x[3]))
    for k,m,c,s,W in u[:6]: print('  ',W,'sum',s,'closest impostor',round((-m)**.5,2),'steps (',c,'positions )')
    for k,m,c,s,W in u[:3]:
        n,dd,g=depth(C,P,W); full=[t for t in g if t[6]==0]; print('   ',W,'reachable',n,'farthest',dd,'slides; balanced with lay-by empty:',len(full),'; layout ring',[((0,)+W)[t] for t in g[0][:6]],'lay-by',((0,)+W)[g[0][6]])
    lay=sum(1 for x in u); import collections
    # how many of the unique sets need a weight parked in the lay-by?
    cnt=0
    w0=[]
    for k,m,c,s,W in u:
        w=np.array((0,)+W)[P]; q=np.array([c_[0] for c_ in C]); r=np.array([c_[1] for c_ in C]); X=w@q;Y=w@r; b=(X==0)&(Y==0); cnt+=int((P[b][:,6]!=0).all())
    print('  of these, balanced only with a weight parked in the lay-by:',cnt)
