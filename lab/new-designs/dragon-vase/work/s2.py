from core import *
import sys, collections
C,S=int(sys.argv[1]),int(sys.argv[2]); sizes=list(map(int,sys.argv[3].split(","))); T=float(sys.argv[4]); ms=int(sys.argv[5])
w=Kit(C,S); rnd=random.Random(int(sys.argv[6]) if len(sys.argv)>6 else 1); t0=time.time(); n=0; best=[]
stat=collections.Counter(); seen=set()
while time.time()-t0<T:
    z=sizes[:]; rnd.shuffle(z); p=random_cut(w,z,rnd,ms)
    if not p: continue
    key=tuple(sorted((a,tuple(sorted(b))) for a,b in p))
    if key in seen: continue
    seen.add(key); n+=1
    til,keys=w.tilings(p,True,200)
    good=[t for t in til if not w.peel(t,keys)[1]]
    stat[len(til),len(good)]+=1
    if len(good)==1 and len(til)>=2:
        al,k2=w.tilings(p,False,3000); best.append((len(til),len(al)/C,p))
print(n,sorted(stat.items())[:40])
best.sort(key=lambda b:(-b[0],-b[1]))
for b in best[:12]: print(b[0],b[1],[(a,sorted(f)) for a,f in b[2]])
print(len(best))
