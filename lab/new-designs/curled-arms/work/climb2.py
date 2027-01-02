import fast64 as fz
from fast64 import *; import sys,pickle
HEAD=(-98,0,26); D=36; ds=4.; d0=-54.
def init(seed):
    global rng; rng=np.random.default_rng(seed)
def rarm(side): return dict(x=rng.uniform(-66,66),py=rng.uniform(20,44),p=rng.uniform(22,62),R=rng.uniform(11,24),tr=rng.uniform(.3,1.4),rin=rng.uniform(6.2,10),h=int(rng.choice([-1,1])),side=int(side),bend=rng.uniform(-.3,.3),bp=rng.uniform(.15,.9),bl=rng.choice([0,1])*rng.uniform(8,22),ba=rng.choice([-1,1])*rng.uniform(50,120))
def geo(a,step=2.6):
    c=curl_pts(a["p"],a["R"],a["rin"],a["tr"],a["h"],a["bend"]); q=discs(c,3.5,2.2,step)
    if a.get("bl",0)>6:
        i=int(a["bp"]*(len(q)-2)); v=q[i+1,:2]-q[i,:2]; w=math.atan2(v[1],v[0])+math.radians(a["ba"]); n=int(a["bl"]/step)+1; u=np.linspace(0,a["bl"],n+1)[1:]
        q=np.r_[q,np.c_[q[i,0]+u*math.cos(w),q[i,1]+u*math.sin(w),np.linspace(2.8,2.2,n)]]
    return (a["x"],a["side"]*a["py"],q)
def okk(g):
    P=[(a["x"],a["side"]*a["py"],5.5) for a in g["arms"]]+[HEAD]+g["rocks"]
    for i in range(len(P)):
        for j in range(i):
            if math.dist(P[i][:2],P[j][:2])<P[i][2]+P[j][2]+(5 if i>=4 or i<3 else 0): return False
    return all(-78<a["x"]<76 and 19<a["py"]<50 and a["rin"]>6.1 and a["R"]>a["rin"]+2 and a["p"]+a["R"]<86 and .2<a["tr"]<1.6 and a["bl"]<26 and .1<a["bp"]<.95 for a in g["arms"]) and all(abs(r[1])>17+r[2] and abs(r[0])<90 and abs(r[1])<72 for r in g["rocks"]) and all(abs(b-a)>=20 for a,b in zip(g["masts"],g["masts"][1:])) and g["masts"][-1]-g["masts"][0]<=88
def board(g): return Board([geo(a) for a in g["arms"]],g["masts"],[HEAD]+g["rocks"],D=D,d0=d0,ds=ds)
def score(g,mp=8):
    b=board(g); H,c,f=b.phases(minpop=mp); K=0
    return H+.6*K+.1*math.log10(1+c[H]),H,K
def rand(nm=3,nr=2):
    while 1:
        s=int(rng.choice([-1,1])); g=dict(arms=[rarm(s),rarm(-s),rarm(rng.choice([-1,1]))],masts=sorted([(i-(nm-1)/2)*72/(nm-1)+rng.normal()*4 for i in range(nm)]),rocks=[(rng.uniform(-70,80),rng.choice([-1,1])*rng.uniform(22,70),5.) for _ in range(nr)])
        if okk(g): return g
def mut(g):
    while 1:
        h=dict(arms=[dict(a) for a in g["arms"]],masts=list(g["masts"]),rocks=list(g["rocks"]))
        for _ in range(rng.integers(1,4)):
            u=rng.random()
            if u<.75:
                a=h["arms"][rng.integers(3)]; k=rng.choice(["x","py","p","R","tr","rin","h","bend","bp","bl","ba"],p=[.16,.12,.14,.12,.12,.06,.02,.05,.07,.08,.06]); 
                if k=="h": a["h"]*=-1
                elif k=="bl" and rng.random()<.4: a["bl"]=0 if a["bl"]>0 else rng.uniform(8,22)
                else: a[k]+=rng.normal()*dict(x=9,py=3,p=5,R=2,tr=.15,rin=.5,bend=.15,bp=.1,bl=3,ba=15)[k]
            elif u<.85: h["masts"][rng.integers(len(h["masts"]))]+=rng.normal()*4; h["masts"].sort()
            elif h["rocks"]:
                i=rng.integers(len(h["rocks"])); x,y,r=h["rocks"][i]; h["rocks"][i]=(x+rng.normal()*8,y+rng.normal()*8,r)
        if okk(h): return h
def climb(secs,nm,nr,stalemax=250,show=True):
    t0=time.time(); allb=[]; n=0
    while time.time()-t0<secs:
        c=[rand(nm,nr) for _ in range(12)]; cs=[score(g) for g in c]; n+=12; i=max(range(12),key=lambda k:cs[k][0]); g,s=c[i],cs[i]; stale=0; T0=.5
        while time.time()-t0<secs and stale<stalemax:
            h=mut(g); q=score(h); n+=1
            if q[0]>=s[0] or rng.random()<math.exp((q[0]-s[0])/T0):
                stale=0 if q[0]>s[0]+.05 else stale+1; g,s=h,q; allb.append((s,g))
            else: stale+=1
            T0=max(.05,T0*.99)
        allb.sort(key=lambda z:-z[0][0]); allb=allb[:60]
        if show: print(round(time.time()-t0),n,[round(float(v),2) for v in s],"best",allb[0][0],flush=True)
    return allb
if __name__=="__main__" :
    seed,secs,nm,nr=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); init(seed)
    r=climb(secs,nm,nr); pickle.dump(r,open(f"e{seed}.pkl","wb"))
