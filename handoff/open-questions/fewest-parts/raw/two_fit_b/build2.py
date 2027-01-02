# modes 2k = point to bar k, 2k+1 = gap, 2n = cross (edge blocks only)
import sys
from build import blocks
def machine(n,A):
    V,E=blocks(n,A); X=2*n
    bars=[];cuts=[]
    for j in range(n):
        pos=[]
        for v in (0,1):
            k=len(pos)
            for s in V:
                if s[j]==v: pos+=[(s,None,m) for m in range(X)]
            for s,i in E:
                if i!=j and s[j]==v: pos+=[(s,i,m) for m in range(X+1)]
            if k==len(pos): pos.append(None)
            if v==0:c=len(pos)
        bars.append(pos);cuts.append(c)
    def near(p,q):
        if p[:2]==q[:2]: return True
        if (p[1] is None)==(q[1] is None): return False
        if p[1] is not None: p,q=q,p
        if q[2]==X: return False
        return all(a==b for k,(a,b) in enumerate(zip(p[0],q[0])) if k!=q[1])
    def ptr(p): return p[1] if p[2]==X else p[2]//2 if p[2]%2==0 and p[2]//2!=p[1] else None
    def legal(x,a,y,b):
        p=bars[x][a];q=bars[y][b]
        if p is None or q is None: return False
        pt=False
        for u,v,w,r in ((p,q,y,b>=cuts[y]),(q,p,x,a>=cuts[x])):
            if ptr(u)==w:
                if u[2]!=X and u[0][w]!=int(r): continue
                pt=True
        return pt or (abs(p[2]-q[2])<=1 and near(p,q))
    return [len(b) for b in bars],cuts,legal,bars
