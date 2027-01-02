import random, itertools
from collections import deque
def build(n,K,A):
    # A[j][r] = set of parts that must be out
    L=2*K*n; R=L+2*K-2
    shape=[]
    for i in range(n):
        s={(x,0,i) for x in range(L+1)}|{(2*K*i,-1,i)}
        for l in range(n):
            if l!=i:
                for r in range(K):
                    if i in A[l][r]: s.add((2*(K*l+r),1,i))
        shape.append(s)
    def wall(x,y,z):
        if not(-1<=x<=R+1 and -5<=y<=4 and -2<=z<=n): return False
        if x in(-1,R+1) or y in(-5,4) or z==-2: return True
        if z==n and y<=0: return True
        if y==1 and z>=0 and x%2: return True
        if y==3 and x%2: return True
        return False
    return shape,wall,R
def leave(n,K,shape,wall,out,j):
    occ=set().union(*[shape[i] for i in range(n) if i!=j and i not in out]) if n>1 else set()
    def ok(d): return not any((c in occ) or wall(*c) for c in ((x+d[0],y+d[1],z+d[2]) for x,y,z in shape[j]))
    assert ok((0,0,0))
    seen={(0,0,0)};q=deque(seen)
    while q:
        d=q.popleft()
        if j+d[2]>n: return True
        for a in range(3):
            for s in(1,-1):
                e=list(d);e[a]+=s;e=tuple(e)
                if e not in seen and ok(e): seen.add(e);q.append(e)
    return False
random.seed(1)
for n,K in((1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(4,2)):
    for t in range(6):
        A=[[frozenset(i for i in range(n) if i!=j and random.random()<.5) for r in range(K)] for j in range(n)]
        sh,w,R=build(n,K,A)
        for m in range(2**n):
            out={i for i in range(n) if m>>i&1}
            for j in range(n):
                if j in out: continue
                assert leave(n,K,sh,w,out,j)==any(a<=out for a in A[j]),(n,K,A,out,j)
    print(n,K,'ok')
