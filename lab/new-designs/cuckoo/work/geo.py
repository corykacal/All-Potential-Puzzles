import numpy as np, math
rng=np.random.default_rng(1)
D=np.arange(-30,1,1.0); T=np.linspace(0,1,25)
def segd(p,a,b):
    d=b-a; t=np.clip(((p-a)@d)/max(d@d,1e-9),0,1); return np.min(np.hypot(*(p-(a+t[:,None]*d)).T))
def P(r,a): a=np.radians(a); return np.stack([r*np.sin(a),r*np.cos(a)],-1)
def score(q,full=False):
    R1,R2,R3,X,a1,a2,i1,o1,i2,o2,i3,o3,sp1,sp2=q; PEG=3.0; R={1:R1,2:R2,3:R3}; MU={1:15,2:0,3:15}; ext={1:(i1,o1),2:(i2,o2),3:(i3,o3)}
    if min(R1,R2,R3)<=X+.5: return -9
    y={l:-math.sqrt(R[l]**2-X*X) for l in R}; hw=1.4; aw=1.0
    # left side, hour 0, dial frame: absolute angle a -> dial angle a (h=0); click: dial angle runs down by 30
    paths={}
    for l in R: a=180+math.degrees(math.asin(X/R[l])); paths['c',l]=P(R[l],a+D)
    for l in(1,2): yy=y[l]+T*(y[l+1]-y[l]); paths['m',l]=np.stack([-X+0*yy,yy],-1)
    K={1:6,2:7,3:7}; Q={1:7,2:7}; cen={1:0,2:15}; res=[]
    for l in R:
        for k in range(4,10):
            A=P(ext[l][0]+hw,30*k+MU[l]);B=P(ext[l][1]-hw,30*k+MU[l])
            for n,p in paths.items():
                d=segd(p,A,B)-hw-PEG
                res.append((-d-2.2 if n==('c',l) and k==K[l] else d-1.0 if n[0]=='m' else d-.9, n,'mark',l,k,d))
    for l,(r,s) in {1:(a1,sp1),2:(a2,sp2)}.items():
        for k in range(4,10):
            c=30*k+cen[l]; g=P(r,c+np.linspace(-s,s,13))
            for n,p in paths.items():
                d=np.min(np.hypot(p[:,None,0]-g[None,:,0],p[:,None,1]-g[None,:,1]))-aw-PEG
                res.append((-d-2.2 if n==('m',l) and k==Q[l] else d-.9, n,'arc',l,k,d))
    res.sort(key=lambda t:t[0]); return res if full else res[0][0]
q=np.array([49,39,29.5,26,44,34.5,45,53.5,35,43,25,32,13,13],float); best=score(q); s=1.0
for it in range(9000):
    c=q+rng.normal(0,s*(1-it/9500),14)*(rng.random(14)<.35)
    if c[0]>51 : continue
    v=score(c)
    if v>=best: best,q=v,c
print(best,np.round(q,2).tolist()); [print(x) for x in score(q,True)[:6]]
