import sys; seed=int(sys.argv[1]); T=float(sys.argv[2]); K=sys.argv[3:]; sys.argv=['x']
from s2 import *
import s2
AW=(3,4,5); HT=(2,3,4,5,6)
QS=np.array([h1+8*c1+64*b1+512*h2+4096*c2+32768*b2 for h1 in AW for c1 in HT for b1 in range(8) for h2 in AW for c2 in HT for b2 in range(8)])
def quarrel(a,b,N=8,F=48):
    C,U=tables(build(a,b),F)
    if not legal(C,U,(0,)*6,F//N): return None
    cnt,dist,h,far,E=bfs(C,U,[0],N,F)
    q=QS if N==8 else np.array([enc([x*(N//8) for x in dec(s,8)],N) for s in QS])
    d=dist[q]; k=int(d.argmax()); return int(d.max()),cnt,len(h)-1,dec(QS[k],8),round(E/cnt,1)
if __name__=="__main__":
    rnd=s2.rnd=random.Random(seed); t0=time.time(); n=0; best=[]; ini=[(((1,23,90,76,1.4),(90,33,66)),((-1,25,150,40,1.4),(90,22,72))),(((1,23,150,76,1.4),(110,28,38)),((-1,25,150,40,.7),(110,26,44))),(((1,27,60,68,.7),(-75,28,58)),((-1,25,150,40,.7),(110,26,44)))]
    while time.time()-t0<T:
        n+=1
        if ini and seed%3: a,b=ini.pop()
        elif best and rnd.random()<.75: k=rnd.choice(best[:8]); a,b=mut(k[2]),mut(k[3])
        else: a=(rt(),rp()); b=(rt(),rp())
        if any(x[2:4]==(a,b) for x in best): continue
        r=quarrel(a,b)
        if r: best.append((r[0],r[1],a,b)+r[2:]); best.sort(key=lambda x:-x[0]); best=best[:25]
    print(n,"tried"); best=[b+(quarrel(b[2],b[3],16)[:1],) for b in best[:10]]
    for b in best: print(b)
    pickle.dump(best,open("q_%d.pkl"%seed,"wb"))
