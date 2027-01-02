import sys, itertools, math
from pg import *
graphs = {
 'C123': (1, [(0,0,1),(0,0,2),(0,0,3)]),
 'C12': (1, [(0,0,1),(0,0,2)]),
 'tristrip': (2, [(0,0,1),(1,1,1),(0,1,0),(0,1,1)]),
 'k4strip': (2, [(0,0,1),(1,1,1),(0,1,0),(0,1,1),(1,0,1)]),
 'C1234': (1, [(0,0,1),(0,0,2),(0,0,3),(0,0,4)]),
 'C124': (1, [(0,0,1),(0,0,2),(0,0,4)]),
 'C134': (1, [(0,0,1),(0,0,3),(0,0,4)]),
}
name=sys.argv[1]; Lmax=int(sys.argv[2]); Nmax=int(sys.argv[3]); terms=int(sys.argv[4]); maxcost=int(sys.argv[5])
vp,E=graphs[name]; ne=len(E); r=ne-vp
cyc=cycles(vp,E,Lmax); print('cycles',len(cyc))
cols=combos(cyc,Nmax,terms); print('columns',len(cols))
colL=[]
for c in cols:
    L=[0]*ne
    for (i,n),v in c.items(): L[i]+=abs(v)
    colL.append(L)
res=[]
def gen(start,S,L):
    if len(S)==r:
        yield tuple(S),L; return
    for j in range(start,len(cols)):
        L2=[a+b for a,b in zip(L,colL[j])]
        if sum(max(0,x-2) for x in L2)>maxcost: continue
        yield from gen(j+1,S+[j],L2)
for S,L in gen(0,[],[0]*ne):
    cost=sum(max(0,x-2) for x in L)
    if cost==0: continue
    # crude upper bound on log2 M: sum over r largest row l2 norms -> skip if cannot beat 1/3
    c,LL,b=evaluate([cols[j] for j in S],ne,r)
    if b is None: continue
    rate=b[0]/cost
    res.append((rate,cost,b[0],b[1],[sorted(cols[j].items()) for j in S]))
res.sort(key=lambda x:-x[0])
for x in res[:12]: print(round(x[0],4),x[1],round(x[2],3),x[3],x[4])
