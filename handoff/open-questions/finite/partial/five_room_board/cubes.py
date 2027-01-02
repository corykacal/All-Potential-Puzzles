"""cubes.py n W H listfile [strict] : decide the board W x H with the row marks fixed to each line of the list"""
import sys,time
from sat2 import *
n,W,H=map(int,sys.argv[1:4]); strict='strict' in sys.argv[5:]; part=[a for a in sys.argv[5:] if '/' in a]
L=[tuple(map(int,l.split()))[:3] for l in open(sys.argv[4])]
if part: i,k=map(int,part[0].split('/')); L=L[i::k]
T=time.time();sat=0
for r in L:
    t=time.time(); e=Enc(W,H,n,flips=False,rows=r,strict=strict); S=e.solver(); o=e.run(S)
    print(W,H,n,'strict' if strict else 'contact',r,'SAT' if o else 'UNSAT',f'{time.time()-t:.1f}s',flush=True)
    if o: sat+=1; show(o,W,H)
    S.delete()
print('DONE',W,H,len(L),'cases',sat,'sat',f'{time.time()-T:.0f}s')
