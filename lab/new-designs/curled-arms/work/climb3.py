import fast64 as fz
from fast64 import *; import climb2 as c2, sys, pickle
L2=C.CDLL(__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"libf2.so")))
D=36; ds=4.; d0=-54.
def phases2(b,maxk=40,mp=4,depth=False):
    cnt=np.zeros(maxk+2,"i8"); fi=np.zeros(maxk+2,"i4"); dep=np.zeros((b.D,T,T),"u1") if depth else None
    k=L2.phases2(b.D,pp(b.A[0]),pp(b.A[1]),pp(b.B[0,1]),maxk,mp,pp(cnt),pp(fi),pp(dep)); return (k,cnt,fi)+((dep,) if depth else ())
def rarm(s,nb):
    a=c2.rarm(s); a["bl"]=0; a["barbs"]=[[c2.rng.uniform(.15,1),c2.rng.uniform(7,22),c2.rng.choice([-1,1])*c2.rng.uniform(50,120)] for _ in range(nb)]; return a
def geo(a,step=2.6):
    c=curl_pts(a["p"],a["R"],a["rin"],a["tr"],a["h"],a["bend"]); q=discs(c,3.5,2.3,step); n0=len(q); out=[q]
    for bp,bl,ba in a["barbs"]:
        i=int(bp*(n0-2)); v=q[i+1,:2]-q[i,:2]; w=math.atan2(v[1],v[0])+math.radians(ba); n=int(bl/step)+1; u=np.linspace(0,bl,n+1)[1:]
        out.append(np.c_[q[i,0]+u*math.cos(w),q[i,1]+u*math.sin(w),np.linspace(2.8,2.3,n)])
    return (a["x"],a["side"]*a["py"],np.concatenate(out))
def okk(g):
    P=[(a["x"],a["side"]*a["py"],5.5) for a in g["arms"]]+[c2.HEAD]+g["rocks"]
    for i in range(len(P)):
        for j in range(i):
            if math.dist(P[i][:2],P[j][:2])<P[i][2]+P[j][2]+5: return False
    return all(-78<a["x"]<76 and 19<a["py"]<50 and a["rin"]>6.1 and a["R"]>a["rin"]+2 and a["p"]+a["R"]<86 and .2<a["tr"]<1.5 and all(.1<b[0]<=1 and 6<b[1]<26 and 40<abs(b[2])<140 for b in a["barbs"]) for a in g["arms"]) and all(abs(r[1])>17+r[2] and abs(r[0])<90 and abs(r[1])<72 for r in g["rocks"]) and all(abs(b-a)>=18 for a,b in zip(g["masts"],g["masts"][1:])) and g["masts"][-1]-g["masts"][0]<=92
def board(g,ds=ds,clr=.5): return Board([geo(a) for a in g["arms"]],g["masts"],[c2.HEAD]+g["rocks"],D=int(144/ds),d0=d0,ds=ds,clr=clr)
def score(g):
    b=board(g); H,c,f=phases2(b,mp=3); return H+.1*math.log10(1+c[H]),H
def rand(nm,nr,nb):
    r=c2.rng
    while 1:
        s=int(r.choice([-1,1])); g=dict(arms=[rarm(s,nb),rarm(int(r.choice([-1,1])),nb)],masts=sorted([(i-(nm-1)/2)*80/max(1,nm-1)+r.normal()*4 for i in range(nm)]),rocks=[(r.uniform(-70,80),r.choice([-1,1])*r.uniform(22,70),5.) for _ in range(nr)])
        if okk(g): return g
def mut(g):
    r=c2.rng
    while 1:
        h=dict(arms=[dict(a,barbs=[list(b) for b in a["barbs"]]) for a in g["arms"]],masts=list(g["masts"]),rocks=list(g["rocks"]))
        for _ in range(r.integers(1,4)):
            u=r.random(); a=h["arms"][r.integers(len(h["arms"]))]
            if u<.55:
                k=r.choice(["x","py","p","R","tr","rin","h","bend"],p=[.2,.16,.18,.16,.14,.07,.02,.07])
                if k=="h": a["h"]*=-1
                else: a[k]+=r.normal()*dict(x=9,py=3,p=5,R=2,tr=.15,rin=.5,bend=.15)[k]
            elif u<.8 and a["barbs"]: b=a["barbs"][r.integers(len(a["barbs"]))]; k=r.integers(3); b[k]+=r.normal()*(.1,3,15)[k]
            elif u<.9: h["masts"][r.integers(len(h["masts"]))]+=r.normal()*4; h["masts"].sort()
            elif h["rocks"]: i=r.integers(len(h["rocks"])); x,y,R=h["rocks"][i]; h["rocks"][i]=(x+r.normal()*8,y+r.normal()*8,R)
        if okk(h): return h
def climb(secs,nm,nr,nb,stalemax=600):
    t0=time.time(); allb=[]; n=0; tops=[]
    while time.time()-t0<secs:
        c=[rand(nm,nr,nb) for _ in range(40)]; cs=[score(g) for g in c]; n+=40; i=max(range(40),key=lambda k:cs[k][0]); g,s=c[i],cs[i]; stale=0; T0=.5; bs=s
        while time.time()-t0<secs and stale<stalemax:
            h=mut(g); q=score(h); n+=1
            if q[0]>=s[0] or c2.rng.random()<math.exp((q[0]-s[0])/T0): g,s=h,q
            if s[0]>bs[0]+.01: bs=s; stale=0; allb.append((s,g))
            else: stale+=1
            T0=max(.06,T0*.995)
        allb.sort(key=lambda z:-z[0][0]); allb=allb[:60]; tops.append(bs[1])
    print(nm,nr,nb,n,"tops",tops,"best",allb[0][0] if allb else None,flush=True); return allb
if __name__=="__main__":
    seed,secs,nm,nr,nb=int(sys.argv[1]),float(sys.argv[2]),*map(int,sys.argv[3:6]); c2.init(seed)
    r=climb(secs,nm,nr,nb); pickle.dump(r,open(f"g{seed}.pkl","wb"))
