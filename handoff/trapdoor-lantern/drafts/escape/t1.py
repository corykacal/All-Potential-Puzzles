import sys,time; sys.path.insert(0,'/home/user/work/lantern/final/attack/escape')
from places import *
b=Board('/tmp/w_escape/stl/seed9_medium'); L=b.L
k=int(sys.argv[1]); p=L['clickPath'][k]; w=p[:4]; f=p[7]
t=time.time(); S=Scene(pieces(b,w,p[4:7])); G=Grid(S,(-47,-47,-30),(47,47,122),0.5,keep=6.0,most=9.0); print(p,'grid',time.time()-t)
T=regions(G,L,w); src={0:'P0',1:'P1',2:'P2',3:'P3',4:'C'}[f]; names=[n for n in T if n!=src]
for s in ([src]):
    t=time.time(); W=G.ways(T[s],[T[n] for n in names]); print('ways',time.time()-t)
    for n,(v,at) in zip(names,W):
        print(s,'->',n,round(v,3),at, end=' ')
        if at is not None: t=time.time(); print('refined',G.refine(T[s],v,at),round(time.time()-t,2))
        else: print()
