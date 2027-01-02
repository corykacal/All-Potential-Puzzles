# n=2, two copies, Theorem 1. One gate of fan-in 4 (D itself), stored with duplicates. Every closed face of the move graph: preimage must collapse to a point.
from comp import *
import sys,time
mode=sys.argv[1]
V=list(it.product((0,1),repeat=2)); tot=0; mx=0; t=time.time(); bad=0
for k in range(0,16):
    R={v for i,v in enumerate(V) if k>>i&1}
    def legal(y1,y2,z1,z2):
        y,z=(y1,y2),(z1,z2)
        return int(y in R and z in R and (y1!=z1)+(y2!=z2)<=1)
    D=Circ()
    if mode in('one','onesplit'): o=D.add(legal,('y',0),('y',1),('z',0),('z',1))
    if mode=='three': # C(y), C(z) gates with fan-in 2, then one gate joining them with the distance test
        f=lambda a,b:int((a,b) in R)
        p=D.add(f,('y',0),('y',1)); q=D.add(f,('z',0),('z',1))
        o=None
    C,N,b=machine(2,2,D.g,o if o else ('c',1),minimal=True,dosplit=(mode=='onesplit'),order=0)
    if mode=='three':
        # bounded clauses instead of a gate for the joining step
        for i in range(2):
            a=2+i*(1+8+2); na=-(a+1); y=[a+1,a+2]; z=[a+3,a+4]; gg=[a+9,a+10]
            C+=[[na,gg[0]+1],[na,gg[1]+1],[na,y[0]+1,-(z[0]+1),y[1]+1,-(z[1]+1)]]
    if k in(1,7): print('N',N,'clauses',len(C))
    F=[(y,z) for y,z in faces(2) if legal(*y,*z)]
    qs=[[(i,y[i]) for i in range(2) if y[i]==z[i]] for y,z in F]
    res=run(C,N,qs+[[]]+[[(0,v[0]),(1,v[1])] for v in V if v not in R],lim=6000000)
    for q,r in zip(F,res):
        tot+=1; 
        if not r.startswith('cells') or ' rest 1 |' not in r: bad+=1; print('NOT POINT',R,q,r)
        else: mx=max(mx,int(r.split()[1]))
    nv=len(R); ne=sum(y!=z for y,z in F)
    print(k,sorted(R),'graph V,E',nv,ne,'whole:',res[len(F)],'illegal readings empty:',all(r.startswith('cells 0') for r in res[len(F)+1:])); sys.stdout.flush()
print(mode,'preimages',tot,'max cells',mx,'bad',bad,f'{time.time()-t:.0f}s')
