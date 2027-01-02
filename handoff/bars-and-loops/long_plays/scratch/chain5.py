# chain of n bars with five places: bar i (upper) at 0 or 4 needs the bar below at 0, at 2 needs it at 4
import sys
from collections import deque
from itertools import product
def legal(x): return all((x[i+1] in (1,3)) or x[i]==(4 if x[i+1]==2 else 0) for i in range(len(x)-1))
def bfs(n,k,legal,s):
    d={s:0};q=deque([s])
    while q:
        x=q.popleft()
        for i in range(n):
            for e in(-1,1):
                if 0<=x[i]+e<k:
                    y=x[:i]+(x[i]+e,)+x[i+1:]
                    if y not in d and legal(y): d[y]=d[x]+1;q.append(y)
    return d
for n in range(1,8):
    d=bfs(n,5,legal,(0,)*n);t=(0,)*(n-1)+(4,)
    deg=[sum(1 for i in range(n) for e in(-1,1) if 0<=x[i]+e<5 and legal(x[:i]+(x[i]+e,)+x[i+1:])) for x in d]
    print(n,len(d),d[t],4*(2**n-1),max(d.values()),max(deg),deg.count(1), sum(map(legal,product(range(5),repeat=n))) if n<7 else '')
# three places, at most four contacts: digits d1..dn (0,1,2) and helpers z1..z(n-2) (0,1)
def leg3(n):
    def f(x):
        d=x[:n];z=x[n:]
        if any(v>1 for v in z):return False
        for i in range(len(z)):
            if z[i] and d[i]!=0:return False
            if z[i] and i and not z[i-1]:return False
        for i in range(1,n):
            if d[i]==1 and d[i-1]!=2:return False
            if d[i]==1 and i>=2 and not z[i-2]:return False
        return True
    return f
for n in range(1,9):
    m=n+max(0,n-2);d=bfs(m,3,leg3(n),(0,)*m)
    goal=(0,)*(n-1)+(2,)+(0,)*(m-n)
    print('helpers',n,m,len(d),d[goal],2*(2**n-1))
