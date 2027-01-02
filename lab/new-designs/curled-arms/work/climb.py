from fast import *; import sys,pickle
seed=int(sys.argv[1]); secs=float(sys.argv[2]); nr=int(sys.argv[3]) if len(sys.argv)>3 else 2; rng=np.random.default_rng(seed)
HEAD=(-98,0,26); D=46; ds=3.
def rarm(side): return dict(x=rng.uniform(-66,62),py=rng.uniform(24,42),p=rng.uniform(26,58),R=rng.uniform(13,22),tr=rng.uniform(.5,1.4),rin=rng.uniform(6.2,9),h=int(rng.choice([-1,1])),side=int(side),bend=0.)
def geo(a): return (a["x"],a["side"]*a["py"],discs(curl_pts(a["p"],a["R"],a["rin"],a["tr"],a["h"],a["bend"]),3.5,2.2,2.6))
def okk(g):
    P=[(a["x"],a["side"]*a["py"],5.5) for a in g["arms"]]+[HEAD]+g["rocks"]
    for i in range(len(P)):
        for j in range(i):
            if math.dist(P[i][:2],P[j][:2])<P[i][2]+P[j][2]+(5 if i>=4 or i<3 else 0): return False
    return all(-78<a["x"]<72 and 23<a["py"]<48 and a["rin"]>6.1 and a["R"]>a["rin"]+2 and a["p"]+a["R"]<82 and .3<a["tr"]<1.6 for a in g["arms"]) and all(abs(r[1])>17+r[2] and abs(r[0])<90 and abs(r[1])<72 for r in g["rocks"]) and all(abs(b-a)>=22 for a,b in zip(g["masts"],g["masts"][1:])) and g["masts"][-1]-g["masts"][0]<=84
def score(g,**k):
    b=Board([geo(a) for a in g["arms"]],g["masts"],[HEAD]+g["rocks"],D=D,d0=-54.,ds=ds); K,c,f=b.layers(minpop=60); return K+.12*math.log10(1+c[K]) -.0005*f[K]*(ds)
def rand():
    while 1:
        s=int(rng.choice([-1,1])); g=dict(arms=[rarm(s),rarm(-s),rarm(rng.choice([-1,1]))],masts=sorted([-36+rng.normal()*4,rng.normal()*5,36+rng.normal()*4]),rocks=[(rng.uniform(-70,80),rng.choice([-1,1])*rng.uniform(22,70),5.) for _ in range(nr)])
        if okk(g): return g
def mut(g):
    while 1:
        h=dict(arms=[dict(a) for a in g["arms"]],masts=list(g["masts"]),rocks=list(g["rocks"]))
        for _ in range(rng.integers(1,4)):
            u=rng.random()
            if u<.7:
                a=h["arms"][rng.integers(3)]; k=rng.choice(["x","py","p","R","tr","rin","h","bend"],p=[.2,.15,.18,.14,.16,.08,.03,.06]); 
                if k=="h": a["h"]*=-1
                else: a[k]+=rng.normal()*dict(x=9,py=3,p=5,R=2,tr=.15,rin=.5,bend=.15)[k]
            elif u<.82: h["masts"][rng.integers(3)]+=rng.normal()*4; h["masts"].sort()
            elif h["rocks"]:
                i=rng.integers(len(h["rocks"])); x,y,r=h["rocks"][i]; h["rocks"][i]=(x+rng.normal()*8,y+rng.normal()*8,r)
        if okk(h): return h
if __name__=="__main__":
    t0=time.time(); allb=[]; n=0
    while time.time()-t0<secs:
        g=max((rand() for _ in range(1)),key=lambda q:0); s=score(g); n+=1; stale=0; T0=.35
        while time.time()-t0<secs and stale<70:
            h=mut(g); q=score(h); n+=1; 
            if q>=s or rng.random()<math.exp((q-s)/T0): 
                stale=0 if q>s+.02 else stale+1; g,s=h,q; allb.append((s,g))
            else: stale+=1
            T0=max(.04,T0*.985)
        allb.sort(key=lambda z:-z[0]); allb=allb[:40]; print(round(time.time()-t0),n,round(s,2),"best",round(allb[0][0],2),flush=True)
    pickle.dump(allb,open(f"c{seed}.pkl","wb"))
