import sys
sys.path.insert(0,'/home/user/swarm/longest_plays/lab')
from collections import deque, Counter
from longest_plays import cells, charges, used, distance
def path(line,k):
    w=line.split(); s=tuple(map(int,w[w.index('start')+1])); e=tuple(map(int,w[w.index('end')+1])); n=len(s)
    ok={}
    for m in w[w.index('masks')+1:]:
        ij,h=m.split(':'); i,j=int(ij[0]),int(ij[1]); h=int(h,16)
        ok[i,j]={(a,b) for a in range(k) for b in range(k) if h>>(a*k+b)&1}
    legal=lambda p: all((p[i],p[j]) in v for (i,j),v in ok.items())
    back={s:None}; q=deque([s])
    while q:
        p=q.popleft()
        for i in range(n):
            for a in (p[i]-1,p[i]+1):
                r=p[:i]+(a,)+p[i+1:]
                if 0<=a<k and r not in back and legal(r): back[r]=p; q.append(r)
    out=[]; p=e
    while p is not None: out.append(p); p=back[p]
    return out[::-1]
if __name__=="__main__":
    k=int(sys.argv[2])
    for line in open(sys.argv[1]):
        if line.startswith('best') : last=line
    P=path(last,k); n=len(P[0])
    print(len(P)-1,' '.join(''.join(map(str,p)) for p in P))
    print('moves per bar',[sum(a[i]!=b[i] for a,b in zip(P,P[1:])) for i in range(n)])
    V=set(cells(P)); print('visited cells',len(V),'of',(k-1)**n,'charges',len(charges(P,k)))
    print('order',''.join(str(next(i for i in range(n) if a[i]!=b[i])+1) for a,b in zip(P,P[1:])))
    u=used(P)
    for i in range(n):
        for j in range(i): print(i+1,j+1,'forbidden',[(a,b) for a in range(k) for b in range(k) if (i,j,a,b) not in u])
