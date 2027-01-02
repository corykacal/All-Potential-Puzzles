import time,sys
from vis3 import search
from hull import test
t0=time.time(); good=[]
for box,L in (([(-1,1),(-1,2),(0,1)],16),([(-1,1),(0,2),(0,2)],16),([(-1,1),(-1,2),(0,1)],18)):
    f=search(L,box,limit=8)
    print(L,box,len(f),f[0][0] if f else None,round(time.time()-t0,1),flush=True)
    for k,path in f[:400]:
        if time.time()-t0>50: break
        b,H,lo,hi=test(path)
        if b[:3]==[1,1,0] and not any(c[0]==3 and c[1]==3 for c in H):
            good.append((k,path)); print("GOOD",k,b,path,lo,hi,len(H),flush=True)
            if len(good)>6: sys.exit()
print(time.time()-t0)
