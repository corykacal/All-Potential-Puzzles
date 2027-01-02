import sys
from collections import deque
def look(R,k,a,goal,circ=0,m=4,show=True):
    ok=lambda x,y:(R>>(x*m+y))&1
    print('forbidden (x, clockwise next):',[(x,y) for x in range(m) for y in range(m) if not ok(x,y)])
    def nb(p):
        for i in range(k):
            for d in(-1,1):
                y=p[i]+d
                if circ:y%=m
                elif not 0<=y<m: continue
                if ok(p[i-1],y) and ok(y,p[(i+1)%k]): yield p[:i]+(y,)+p[i+1:]
    s=(a,)*k;D={s:0};par={};Q=deque([s])
    while Q:
        p=Q.popleft()
        for n in nb(p):
            if n not in D:D[n]=D[p]+1;par[n]=p;Q.append(n)
    g=tuple(map(int,goal));pa=[g]
    while pa[-1]!=s:pa.append(par[pa[-1]])
    if show:print(' '.join(''.join(map(str,p)) for p in pa[::-1]))
    print('reach',len(D),'ecc',max(D.values()),'deg path',[len(list(nb(p))) for p in pa[::-1]])
    return D,pa[::-1],nb
if __name__=='__main__':
    for k in (3,4,5,6,7):
        g='02'+'0'*(k-2)
        D,pa,nb=look(32221,k,2,g)
        z=sorted((D[p],''.join(map(str,p))) for p in D if p.count(0)>=k-1); print(k,z[:12])
