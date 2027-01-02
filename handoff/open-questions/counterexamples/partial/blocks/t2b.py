from findm import *
P5={i:{j for j in (i-1,i+1) if 0<=j<5} for i in range(5)}
C5={i:{(i+1)%5,(i-1)%5} for i in range(5)}
for n in (6,7):
    t=time.time(); r,it=find(P5,'free',n,False,120); print('path5',n,r if r in(None,'time') else 'found',it,round(time.time()-t,1),flush=True)
    if r and r!='time': break
