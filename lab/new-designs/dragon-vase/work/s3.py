from core import *
import sys, collections
C,S=int(sys.argv[1]),int(sys.argv[2]); sizes=list(map(int,sys.argv[3].split(","))); T=float(sys.argv[4]); ms=int(sys.argv[5])
w=Kit(C,S); rnd=random.Random(int(sys.argv[6]) if len(sys.argv)>6 else 1); t0=time.time(); n=0; best=[]
seen=set()
while time.time()-t0<T:
    z=sizes[:]; rnd.shuffle(z); p=random_cut(w,z,rnd,ms)
    if not p: continue
    key=tuple(sorted((a,tuple(sorted(b))) for a,b in p))
    if key in seen: continue
    seen.add(key); n+=1
    til,keys=w.tilings(p,True,200)
    good=[t for t in til if not w.peel(t,keys)[1]]
    al,k2=w.tilings(p,False,3000)
    b=sum(1 for t in al if not w.peel(t,k2)[1]) if len(al)<3000 else -1
    best.append((len(til),len(good),len(al)//C,b//C,p))
print(n)
c=collections.Counter((x[0],x[1],min(x[2],50),min(x[3],50)) for x in best)
for k,v in sorted(c.items(),key=lambda kv:(-kv[0][2],kv[0]))[:25]: print(k,v)
print("good1, all many:"); best=[b for b in best if b[1]==1]
best.sort(key=lambda b:(-(b[2]-b[3]),-b[2]))
for b in best[:5]: print(b[:4],[(a,sorted(f)) for a,f in b[4]])
