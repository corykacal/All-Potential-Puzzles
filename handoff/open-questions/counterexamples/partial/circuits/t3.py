from comp import *
import time
def chk(tag,C,N,qs,lim=5000000):
    t=time.time(); r=run(C,N,qs,lim=lim); print(tag,'N',N,[' '.join(x.split('|')[0].split()) for x in r],f'{time.time()-t:.0f}s',flush=True)
y=('y',0);z=('z',0)
# n=1, m=2, equal inputs, raw truth table clauses (repeated and opposite literals are split as they stand)
T={'R={1} AND(y,y)':[(AND,(y,y))],'R={0} NAND(z,z)':[(NAND,(z,z))],'R=all XNOR(y,y)':[(lambda a,b:1-(a^b),(y,y))],'R={} XOR(y,y)':[(XOR,(y,y))],'R=all 3-input':[(lambda a,b,c:int(a==b==c),(y,y,y))]}
for nm,g in T.items():
    for order in range(4):
        C,N,b=machine(1,2,g,('g',0),order=order)
        op=sum(any(-l in c for l in c) for c in machine(1,2,g,('g',0),order=order,dosplit=False)[0])
        if N>31: print(nm,N,'skip');continue
        chk(f'{nm} order {order} taut {op}',C,N,[[],[(0,0)],[(0,1)]])
# n=1, m=3 (one copy more than needed), D=1; each containment clause split alone, and the shared split
for share in (False,True):
  for o in ('full','R={1}','R={0}'):
    out={'full':('c',1),'R={1}':y,'R={0}':None}[o]
    g=[] 
    if out is None: g=[(NOT,(z,))];out=('g',0)
    C,N,b=machine(1,3,g,out,share=share); chk(f'm=3 {o} share={share}',C,N,[[],[(0,0)],[(0,1)]],9000000)
# n=2,m=2 shared
import random
for R in ({(0,0),(0,1),(1,1)},{(0,1),(1,0)},{(0,0),(0,1),(1,0),(1,1)}):
    L=lambda a,b,c,d:int((a,b) in R and (c,d) in R and (a!=c)+(b!=d)<=1)
    C,N,b=machine(2,2,[(L,(('y',0),('y',1),('z',0),('z',1)))],('g',0),minimal=True,dosplit=False,share=True)
    chk(f'n=2 shared {sorted(R)}',C,N,[[]]+[[(0,a),(1,b)] for a,b in it.product((0,1),repeat=2)])
# counts
print('D=1, m=n+1: n, m, hidden bits as built, with sharing, clauses as built, shared, m*(n+1)')
for n in (1,2,4,8,16,32):
    a=machine(n,n+1,[],('c',1)); s=machine(n,n+1,[],('c',1),share=True); print(n,n+1,a[1]-n,s[1]-n,len(a[0]),len(s[0]),(n+1)**2, 'max width',max(map(len,s[0])))
