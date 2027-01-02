# list all shortest plays of record length for n=3 (small, exact), up to symmetry
import itertools, sys
from collections import deque
n=int(sys.argv[1]); K=3; rec=2*(2**n-1)
pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
poses=list(itertools.product(range(K),repeat=n))
def closure(m): return {x for x in poses if all((x[i],x[j]) in m[i,j] for i,j in pairs)}
def nb(x):
    for i in range(n):
        for s in (-1,1):
            if 0<=x[i]+s<K: yield x[:i]+(x[i]+s,)+x[i+1:]
def dist(L,s,t):
    d={s:0};q=deque([s])
    while q:
        x=q.popleft()
        if x==t:return d[x]
        for y in nb(x):
            if y in L and y not in d:d[y]=d[x]+1;q.append(y)
found=[]
def rec_(path,m):
    if len(path)-1==rec: found.append(list(path))
    c=path[-1]
    for y in nb(c):
        m2={p:set(v) for p,v in m.items()}
        for (i,j) in pairs:m2[i,j].add((y[i],y[j]))
        if dist(closure(m2),path[0],y)!=len(path):continue
        rec_(path+[y],m2)
for s in poses:
    if all(v<=1 for v in s) and list(s)==sorted(s):
        rec_([s],{(i,j):{(s[i],s[j])} for i,j in pairs})
def canon(path):
    best=None
    for P in (path,path[::-1]):
        for perm in itertools.permutations(range(n)):
            for fl in itertools.product((0,1),repeat=n):
                q=tuple(tuple(2-x[perm[i]] if fl[i] else x[perm[i]] for i in range(n)) for x in P)
                if best is None or q<best:best=q
    return best
cl={canon(p) for p in found}
print(n,len(found),len(cl))
for c in cl: print(' '.join(''.join(map(str,x)) for x in c))
