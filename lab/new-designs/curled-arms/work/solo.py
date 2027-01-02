from eng import *
def table(arm,masts,static,T,d0,ds,D,rm=3.,clr=.5):
    x,y,q=arm; th=np.arange(T)*2*np.pi/T; c,s=np.cos(th)[:,None],np.sin(th)[:,None]
    X=x+c*q[:,0]-s*q[:,1]; Y=y+s*q[:,0]+c*q[:,1]; ok=np.ones(T,bool)
    for sx,sy,r in static: ok&=((X-sx)**2+(Y-sy)**2>=(q[:,2]+r+clr)**2).all(1)
    d=d0+np.arange(D)*ds; A=np.zeros((D,T),bool)
    pos=d[:,None]+np.array(masts)[None]; u,inv=np.unique(np.round(pos,3),return_inverse=True)
    hit=np.array([((X-m)**2+Y**2<(q[:,2]+rm+clr)**2).any(1) for m in u])
    A=ok[None]&~hit[inv.reshape(pos.shape)].any(1)
    return A
def solo(A):
    """rooms of one arm with the ship, and ship strokes to the exit from each: returns per d the list of (strokes,interval)."""
    D,T=A.shape; lab=-np.ones((D,T),int); n=0; rd=[]
    for d in range(D):
        a=A[d]
        if a.all(): lab[d]=n; rd.append(d); n+=1; continue
        st=np.flatnonzero(a&~np.roll(a,1))
        for s0 in st:
            k=s0
            while a[k%T]: lab[d,k%T]=n; k+=1
            rd.append(d); n+=1
    e=set()
    for d in range(1,D):
        m=(lab[d-1]>=0)&(lab[d]>=0); e|=set(zip(lab[d-1][m],lab[d][m]))
    g=dict(n=n,d=np.array(rd),e=np.array(sorted(e)).reshape(-1,2),D=D)
    return g,lab
if __name__=="__main__":
    rng=np.random.default_rng(1); T,D,ds,d0=90,66,2.5,-60; masts=(-38,0,38); from collections import Counter
    cnt=Counter(); t=time.time(); ex=[]
    for k in range(1500):
        py=rng.uniform(26,40); p=rng.uniform(30,62); R=rng.uniform(14,22); tr=rng.uniform(.5,1.5); rin=rng.uniform(6.2,8); px=rng.uniform(-40,40); h=rng.choice([-1,1])
        arm=(px,py,discs(curl_pts(p,R,rin,tr,h),3.5,2.2)); A=table(arm,masts,[(-98,0,26)],T,d0,ds,D); g,lab=solo(A)
        if not g["n"]: continue
        b,*_=strokes(g); m=max(b.values()); cnt[m]+=1; 
        if m>=4: ex.append((m,round(px),round(py),round(p),round(R),round(tr,2),int(h)))
    print(time.time()-t,sorted(cnt.items())); print(sorted(ex,reverse=True)[:20])
