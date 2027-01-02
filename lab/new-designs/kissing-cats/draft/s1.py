import sys,time,random
from model import *
rnd=random.Random(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time(); best=[]; n=0
while time.time()-t0<T:
    n+=1
    def cat():
        t=(rnd.choice([-1,1]),rnd.choice([23,25,27,29]),rnd.choice([20,60,90,120,150,180]),rnd.choice([10,25,40,55,68]))
        ps=[(rnd.choice([-50,-40,-30,-20,-10,0,10,20,30,40,50,90,-90]),rnd.choice([20,22,24,26,28]),rnd.choice([38,44,58,66])) for _ in range(rnd.choice([1,2]))]
        return t,ps
    a=cat(); b=a if rnd.random()<.4 else cat()
    R=[]
    for c in(a,b): R+=[HEAD,np.concatenate([paw(*p) for p in c[1]]),tail(*c[0])]
    C,U=tables(R)
    if not legal(C,U,(0,)*6): continue
    cnt,dist,h,far,E=bfs(C,U,[0])
    best.append((len(h)-1,cnt,a,b,dec(far),round(E/cnt/12,2))); best.sort(key=lambda x:-x[0]); best=best[:12]
print(n,"tried")
for b in best: print(b)
