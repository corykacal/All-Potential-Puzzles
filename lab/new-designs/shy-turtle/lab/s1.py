from core import *
import random, time, json
def hook(rnd):
    w=rnd.choice([7,8,9,10]); hub=rnd.choice([7,8,9,10])
    def arm(dir0):
        L1=rnd.uniform(10,26); L2=rnd.uniform(0,22); t=rnd.uniform(40,130)*rnd.choice([-1,1])
        a=math.radians(dir0); p=[(0,0),(L1*math.cos(a),L1*math.sin(a))]
        b=a+math.radians(t); p.append((p[1][0]+L2*math.cos(b),p[1][1]+L2*math.sin(b)))
        return LineString(p).buffer(w/2,8)
    parts=[Point(0,0).buffer(hub,16),arm(0)]
    k=rnd.choice([1,2,2,3])
    for j in range(1,k): parts.append(arm(rnd.uniform(70,290)))
    return unary_union(parts)
if __name__=="__main__":
    n=int(sys.argv[1]); A=int(sys.argv[2]); T=float(sys.argv[3]); seed=int(sys.argv[4])
    rnd=random.Random(seed); t0=time.time(); res=[]; k=0
    while time.time()-t0<T:
        sh=hook(rnd); k+=1
        R=max(math.hypot(*c) for c in sh.exterior.coords)
        r0=rnd.uniform(.35,.6)*R; r1=R/math.sin(math.pi/n)+1
        rs=np.linspace(r0,r1,18)
        pearl=Point(0,0).buffer(6) if rnd.random()<.5 else None
        S,P,Q=tables(sh,n,rs,A,pearl)
        F=free(S,P,Q,n)
        g=np.zeros(F.shape,bool); g[-1]=True
        D=depth(F,g)
        m=D[:6].max() if (D[:6]>=0).any() else -1
        res.append((int(m),k,shapely.to_wkt(sh,1),float(r0),float(r1),pearl is not None,int((D>=0).sum()),int((F&(D<0)).sum())))
    res.sort(key=lambda x:-x[0]); print(k,[x[0] for x in res[:15]]); json.dump(res[:30],open(f"s1_{n}_{seed}.json","w"))
    for x in res[:4]: print(x[0],x[3:],x[2][:80])
