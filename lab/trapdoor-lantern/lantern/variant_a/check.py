"""Independent re-check, written from the physical description, sharing no code with lantern.js.
1) station model: BFS in clicks and hand moves from every all-up start, and deletion tests.
2) millimetre model: tooth and rim boxes on a 15 deg / 2 mm grid; does off-station play join anything new?"""
import json,sys,itertools
from collections import deque
import numpy as np
from scipy import ndimage
def blocked(L,i,j,ang,drop):
    """ang degrees, drop mm. Does any tooth of bar j collide with the rim of wheel i?"""
    TH=WH=6.0; P=8.0; HT=7.3; HN=8.1   # heights, pitch, tooth / notch angular half widths
    step=360/L["K"]; near=any(abs((o*P+drop)-L["wl"][i]*P)<(TH+WH)/2-1e-9 for o in L["bars"][j]["teeth"])
    if not near: return False
    rel=(L["bars"][j]["at"]*step-ang)%360; c=round(rel/step); off=abs(rel-c*step)
    return not(L["wheels"][i]["notch"][c%L["K"]] and off<=HN-HT)
def tables(L,da,dz):
    A=round(360/da);Z=round((L["S"]-1)*8/dz)+1;W=len(L["wheels"]);B=len(L["bars"])
    return A,Z,{(i,j):np.array([[not blocked(L,i,j,a*da,z*dz) for z in range(Z)] for a in range(A)]) for i in range(W) for j in range(B)}
def solve(L,hand,skipW=None,skipB=None):
    K,S=L["K"],L["S"];W=len(L["wheels"]);B=len(L["bars"])
    A,Z,T=tables(L,180/K,8)           # half stations of the wheels carry the wall between notches
    T={k:t for k,t in T.items() if k[0]!=skipW and k[1]!=skipB}
    okW=lambda a,i,bars:all(T[i,j][a,bars[j]] for j in range(B) if (i,j) in T)
    dist={};q=deque()
    for w in itertools.product(range(0,A,2),repeat=W):
        if all(okW(w[i],i,(0,)*B) for i in range(W)): dist[w+(0,)*B]=0;q.append(w+(0,)*B)
    starts=len(q);best=None
    while q:
        v=q.popleft();d=dist[v]
        if best is None and all(x==S-1 for x in v[W:]):best=d
        for p in range(W+B):
            for s in(-1,1):
                u=list(v)
                while True:
                    if p<W:
                        if not(okW((u[p]+s)%A,p,u[W:]) and okW((u[p]+2*s)%A,p,u[W:])):break
                        u[p]=(u[p]+2*s)%A
                    else:
                        x=u[p]+s
                        if not 0<=x<S or not all(T[i,p-W][u[i],x] for i in range(W) if (i,p-W) in T):break
                        u[p]=x
                    t=tuple(u)
                    if t==v:break
                    if t not in dist:dist[t]=d+1;q.append(t)
                    if not hand:break
    return best,len(dist),starts,dist
def fine(L,dist):
    da,dz=15,2;A,Z,T=tables(L,da,dz);W=len(L["wheels"]);B=len(L["bars"])
    F=np.ones((A,)*W+(Z,)*B,bool)
    for(i,j),t in T.items():
        sh=[1]*(W+B);sh[i]=A;sh[W+j]=Z;F&=t.reshape(sh)
    lab,n=ndimage.label(F)
    par=np.arange(n+1)
    def find(x):
        while par[x]!=x:par[x]=par[par[x]];x=par[x]
        return x
    for i in range(W):                # join across 360 -> 0
        a=np.take(lab,0,axis=i).ravel();b=np.take(lab,A-1,axis=i).ravel();m=(a>0)&(b>0)
        for x,y in np.unique(np.stack([a[m],b[m]],1),axis=0):par[find(x)]=find(y)
    fs=int(60/da);key=lambda v:tuple(x*fs//2 for x in v[:W])+tuple(x*4 for x in v[W:])
    root=find(lab[(0,)*(W+B)])
    # station states in the fine component of the start (which lies in dist)
    got=sum(1 for w in itertools.product(range(0,12,2),repeat=W) for b in itertools.product(range(L["S"]),repeat=B)
            if lab[key(w+b)] and find(lab[key(w+b)])==root)
    return int(F.sum()),got
for L in json.load(open(sys.argv[1] if len(sys.argv)>1 else __file__.replace("check.py","levels.json"))):
    a=L["analysis"];h,n,up,dist=solve(L,True);c,_,_,_=solve(L,False)
    dw=[solve(L,True,skipW=i)[0] for i in range(3)];db=[solve(L,True,skipB=j)[0] for j in range(3)]
    f,got=fine(L,dist)
    # single component of the start alone
    print("level",L["level"],"hand",h,a["hand"],"| click any-start",c,"from 0,0,0",a["click"],"| states from all starts",n,"from 0,0,0",a["states"],"| all-up starts",up,a["upStarts"]["legal"],"| no wheel",dw,"no bar",db,"| fine grid free",f,"station states in start component",got)
    assert h==a["hand"] and got==a["states"]==n and up==a["upStarts"]["legal"]
print("ALL CHECKS PASS")
