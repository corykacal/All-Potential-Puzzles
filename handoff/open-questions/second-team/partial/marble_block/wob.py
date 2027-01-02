import numpy as np
r=14.;h=8.;k=12.
# fibonacci sphere
N=20000
i=np.arange(N)+.5
ph=np.arccos(1-2*i/N);th=np.pi*(1+5**.5)*i
U=np.stack([np.cos(th)*np.sin(ph),np.sin(th)*np.sin(ph),np.cos(ph)],1)
def segd2(Q,a,b):
    a=np.array(a,float);b=np.array(b,float);d=b-a
    t=np.clip(((Q-a)@d)/(d@d),0,1)
    return ((Q-a-t[:,None]*d)**2).sum(1)
def ok(p,segs,rho):
    Q=p+r*U
    m=np.full(len(Q),1e9)
    for a,b in segs: m=np.minimum(m,segd2(Q,a,b))
    return (m<=rho*rho).all()
A=((-34,0,0),(0,0,0));Al=((-34,0,0),(34,0,0))
B1=((0,h,k),(0,34,k));B2=((0,-h,-k),(0,-34,-k))
def explore(segs,rho,own,step,lim):
    # directed search of max excursions in each coordinate + sums, cross-section at several along positions
    a,b=map(np.array,own);d=(b-a)/np.linalg.norm(b-a)
    ax=int(np.argmax(abs(d)));lat=[j for j in range(3) if j!=ax]
    res={}
    for s in S:
        best=[0,0,0,0];rad=0
        for u in np.arange(-lim,lim+1e-9,step):
            for v in np.arange(-lim,lim+1e-9,step):
                p=np.array(a,float)*0
                p=(np.array(b,float) - d*s) if end=='b' else (np.array(a,float)+d*s)
                p[lat[0]]+=u;p[lat[1]]+=v
                if ok(p,segs,rho):
                    best=[min(best[0],u),max(best[1],u),min(best[2],v),max(best[3],v)];rad=max(rad,np.hypot(u,v))
        res[s]=([round(float(x),3) for x in best],round(float(rad),3))
    return res
for dl in (.1,.2):
    rho=r+dl
    S=[-.05,0,2,5,10,17];end='b'
    print('foot,2 partners',dl,explore([A,B1,B2],rho,A,dl/4,3*dl))
    print('foot,1 partner',dl,explore([A,B1],rho,A,dl/4,3*dl))
    S=[0,10];
    print('through',dl,{s:v for s,v in explore([Al,B1],rho,((-34,0,0),(0,0,0)),dl/4,3*dl).items()})
    end='a';S=[-.15,-.05,0,2,5,9]
    print('pulled',dl,explore([A,B1,B2],rho,B1,dl/4,4*dl))
    print('pulled at through',dl,explore([Al,B1],rho,B1,dl/4,4*dl))
