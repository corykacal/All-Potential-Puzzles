import random, itertools, sys
from exchange_rates import *
print('least', least_box(ladder(1),2,4), least_box(ladder(2),2,5), least_box({0:[1],1:[0,1]},2,4), 'k3', least_box(ladder(2),3,5))
for n in (2,3,4):
    sets=[c for r in (1,2) for c in itertools.combinations(range(n),r)]
    best=0
    for choice in itertools.product(sets,repeat=n):
        g={p:list(c) for p,c in enumerate(choice)}
        if max(map(len,choice))==2 and strongly_connected(g):
            W=sum(weights(g,2).values())
            if W>best: best=W; arg=g
    print(n,best,arg, n*2**(n-1))
# free switches
def reading(graph,k):
    N=1<<k; names=list(graph); val=[None]*N; order=sorted(range(N),key=lambda x:(bin(x).count('1'),x))
    sys.setrecursionlimit(10000); cnt=[0]
    def ok(x):
        p=val[x]; seen=set(); free=0
        for i in range(k):
            v=val[x^(1<<i)]
            if v is None: free+=1
            elif v not in graph[p]: return False
            else: seen.add(v)
        return len(graph[p])-len(seen)<=free
    def go(t):
        cnt[0]+=1
        if cnt[0]>3000000: raise TimeoutError
        if t==N: return True
        x=order[t]
        for p in names:
            val[x]=p
            if ok(x) and all(val[x^(1<<i)] is None or ok(x^(1<<i)) for i in range(k)) and go(t+1): return True
        val[x]=None
        return False
    try: return val if go(0) else None
    except TimeoutError: return 'time'
ring=lambda n:{i:sorted({(i+1)%n,(i-1)%n}) for i in range(n)}
star=lambda m:{0:list(range(1,m+1)),**{i:[0] for i in range(1,m+1)}}
spider={0:[1,2,3],1:[0,4],2:[0,5],3:[0,6],4:[1],5:[2],6:[3]}
path=lambda n:{i:[j for j in (i-1,i+1) if 0<=j<n] for i in range(n)}
for name,g in [('ring3',ring(3)),('ring4',ring(4)),('ring5',ring(5)),('ring6',ring(6)),('star3',star(3)),('star4',star(4)),('path4',path(4)),('path5',path(5)),('spider',spider)]:
    print(name,[ (k, r if r in (None,'time') else 'yes') for k in range(1,5) for r in [reading(g,k)]])
# spider by extended Hamming code length 8
H=[x for x in range(256) if bin(x).count('1')%2==0 and not __import__('functools').reduce(lambda a,i:a^(i if x>>i&1 else 0),range(8),0)]
print(len(H))
blocks=set()
for z in range(256):
    if bin(z).count('1')%2==0 and z not in H:
        blocks.add(frozenset(c for c in H if bin(c^z).count('1')==2))
print(len(blocks), {len(b) for b in blocks})
idx={c:i for i,c in enumerate(H)}; B=[sorted(idx[c] for c in b) for b in blocks]
def col(i,c):
    if i==16: return c
    for a in range(3):
        c2=c+[a]
        if all(len({c2[j] for j in b if j<=i})+sum(j>i for j in b)>=3 for b in B):
            r=col(i+1,c2)
            if r: return r
    return None
print('spider 8 switches colouring', col(0,[]))
