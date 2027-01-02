from solo import *
import sys,pickle
seed=int(sys.argv[1]); secs=float(sys.argv[2]); rng=np.random.default_rng(seed)
T,D,ds,d0=60,56,3.0,-60; HEAD=(-98,0,26)
def rarm(side):
    return dict(x=rng.uniform(-62,62),py=rng.uniform(26,40),p=rng.uniform(30,62),R=rng.uniform(14,22),tr=rng.uniform(.5,1.5),rin=rng.uniform(6.2,8),h=int(rng.choice([-1,1])),side=side)
def build(a): return (a["x"],a["side"]*a["py"],discs(curl_pts(a["p"],a["R"],a["rin"],a["tr"],a["h"]),3.5,2.2))
def solos(a,masts):
    g,lab=solo(table(build(a),masts,[HEAD],T,d0,ds,D)); 
    if not g["n"]: return 0
    return max(strokes(g)[0].values())
def joint(arms,masts):
    g=run([build(a) for a in arms],masts,[HEAD],T=T,D=D,d0=d0,ds=ds)
    if g is None or not g["n"]: return None
    b,*_=strokes(g); 
    if not b: return None
    return max(b.values()),g,b
def mutate(a):
    a=dict(a); k=rng.choice(["x","py","p","R","tr","rin"]); sc=dict(x=10,py=3,p=6,R=2,tr=.2,rin=.5)[k]; a[k]+=rng.normal()*sc
    a["py"]=min(max(a["py"],24),44); a["rin"]=max(a["rin"],6.2); a["R"]=max(a["R"],a["rin"]+3); return a
def ok(arms):
    P=[(a["x"],a["side"]*a["py"]) for a in arms]; return all(math.dist(P[i],P[j])>16 for i in range(3) for j in range(i)) and all(abs(a["x"])<75 for a in arms)
best=[];t0=time.time();n=0
while time.time()-t0<secs:
    masts=[(-38,0,38),(-34,0,34),(-30,10,40),(-40,-8,36)][rng.integers(4)]
    arms=[]
    for s in rng.permutation([1,-1,int(rng.choice([-1,1]))]):
        for _ in range(60):
            a=rarm(int(s))
            if solos(a,masts)>=2: arms.append(a); break
    if len(arms)<3 or not ok(arms): continue
    r=joint(arms,masts); n+=1
    if not r: continue
    sc=r[0]; 
    for _ in range(12 if sc>=4 else 3):
        b=[dict(a) for a in arms]; i=rng.integers(3); b[i]=mutate(b[i])
        if not ok(b): continue
        q=joint(b,masts); n+=1
        if q and q[0]>=sc: arms,sc=b,q[0]
    best.append((sc,arms,masts)); 
best.sort(key=lambda z:-z[0]); print(n,[b[0] for b in best][:30]); pickle.dump(best[:30],open(f"b{seed}.pkl","wb"))
