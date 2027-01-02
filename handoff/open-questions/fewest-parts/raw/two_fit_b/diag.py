import sys,itertools
import importlib;m_=importlib.import_module(sys.argv.pop(1));machine=m_.machine
n=int(sys.argv[1]);A=[tuple(map(int,w)) for w in sys.argv[2:]]
sz,c,L,bars=machine(n,A)
T={(x,y):[[L(x,a,y,b) for b in range(sz[y])] for a in range(sz[x])] for x in range(n) for y in range(n) if x<y}
P=[]
def rec(i,p):
    if i==n: P.append(tuple(p));return
    for a in range(sz[i]):
        if all(T[x,i][p[x]][a] for x in range(i)): rec(i+1,p+[a])
rec(0,[])
par={p:p for p in P}
def f(x):
    while par[x]!=x: par[x]=par[par[x]];x=par[x]
    return x
rd=lambda p:tuple(int(p[i]>=c[i]) for i in range(n))
for p in P:
    for i in range(n):
        q=p[:i]+(p[i]+1,)+p[i+1:]
        if q in par and rd(q)==rd(p): par[f(p)]=f(q)
from collections import defaultdict
C=defaultdict(list)
for p in P:C[f(p)].append(p)
by=defaultdict(list)
for k,v in C.items():by[rd(k)].append(v)
sh=getattr(m_,'show',None)
for r in by:
    l=sorted(by[r],key=len)
    print(r,[len(x) for x in l])
    for x in l[:-1][:6]:
        print('   ',len(x),' | '.join(sh(bars[i][a]) for i,a in enumerate(x[0])))
