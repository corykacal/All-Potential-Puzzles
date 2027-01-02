import numpy as np, ctypes, math, sys, time, warnings
from scipy.optimize import minimize
from fractions import Fraction as F
from geo import Geo
warnings.filterwarnings('ignore')
lib=ctypes.CDLL('/root/work/drive_dual/en.so')
dp=np.ctypeslib.ndpointer(np.float64,flags='C');ip=np.ctypeslib.ndpointer(np.int32,flags='C')
lib.en.argtypes=[ctypes.c_int,dp,ip,ip]+[ctypes.c_double]*7+[dp,dp]
def hnf(B):
    B=[list(map(int,r)) for r in B]
    # want lattice rows -> [(p,q),(0,d)]
    while B[1][0]!=0:
        q=B[0][0]//B[1][0]; B[0]=[B[0][0]-q*B[1][0],B[0][1]-q*B[1][1]]; B=[B[1],B[0]]
    p,q=B[0];d=abs(B[1][1])
    if p<0:p,q=-p,-q
    return p,q%d,d
class Grid:
    def __init__(s,geo,U1,U2,q1,q2,mu):
        s.geo,s.U1,s.U2,s.q1,s.q2,s.mu=geo,U1,U2,q1,q2,np.array(mu,float)
        det=U1[0]*U2[1]-U1[1]*U2[0]
        # W=(1,0)= a e1 + b e2, e=U/q
        W=(F(U2[1]*q1,det),F(-U1[1]*q2,det));G=(F(-U2[0]*q1,det),F(U1[0]*q2,det))
        assert all(x.denominator==1 for x in W+G),(W,G)
        s.p,s.q,s.d=hnf([W,G]);s.n=s.p*s.d
        I,J=np.meshgrid(np.arange(s.p),np.arange(s.d),indexing='ij');s.I,s.J=I,J
        idx=lambda i,j:np.where(i>=s.p,(i-s.p)*s.d+(j-s.q)%s.d,i*s.d+j%s.d)
        s.a1=idx(I+1,J).ravel().astype(np.int32);s.a2=idx(I,J+1).ravel().astype(np.int32)
        s.e1=np.array(U1)/q1;s.e2=np.array(U2)/q2
        s.l1=float(geo.norm(s.e1));s.l2=float(geo.norm(s.e2));s.c1=float(geo.c@s.e1);s.c2=float(geo.c@s.e2)
        s.X=(I[...,None]*s.e1+J[...,None]*s.e2) # coords in W,G
    def en(s,t):
        E=np.zeros(2);g=np.zeros(s.n);lib.en(s.n,t,s.a1,s.a2,s.l1,s.l2,s.c1,s.c2,s.mu[0],s.mu[1],float(s.geo.D),E,g);return E,g
    def opt(s,t,it=3000):
        f=lambda x:(lambda o:(float(s.mu@o[0]),o[1]))(s.en(x))
        r=minimize(f,np.ascontiguousarray(t.ravel(),dtype=float),jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxfun=2*it,maxcor=15,ftol=1e-12,gtol=1e-9))
        return r.x,s.en(r.x)[0]
    def lin(s,k): return (s.X@np.array(k,float)).ravel()
    def refine(s,t):
        g=Grid(s.geo,s.U1,s.U2,2*s.q1,2*s.q2,s.mu)
        # point (I,J) of fine: coarse when both even. fill via dictionary of positions
        t=t.reshape(s.p,s.d)
        def val(i,j): # coarse value at integer coords
            k=np.floor_divide(i,s.p);i2=i-k*s.p;j2=(j-k*s.q)%s.d;return t[i2,j2]
        I,J=g.I,g.J
        i0,j0=I//2,J//2;oi,oj=I%2,J%2
        a=val(i0,j0)
        def half(a,b,c): d=b-a+c;d=d-np.round(d);return a+(d-c)/2
        m1=half(a,val(i0+1,j0),s.c1);m2=half(a,val(i0,j0+1),s.c2)
        r=np.where(oi==0,np.where(oj==0,a,m2),m1)
        # both odd: from m2 along e1
        b=half(val(i0+1,j0),val(i0+1,j0+1),s.c2);mm=half(m2,b,s.c1)
        r=np.where((oi==1)&(oj==1),mm,r);return g,r.ravel()
    def vort(s,t):
        d1=t[s.a1]-t+s.c1;d1-=np.round(d1);d2=t[s.a2]-t+s.c2;d2-=np.round(d2)
        cu=np.rint(d1+d2[s.a1]-d1[s.a2]-d2).astype(int);i=np.nonzero(cu)[0]
        # mean gradient class N: mean p.u1 , p.u2
        A=np.array([s.e1,s.e2]);N=np.linalg.solve(A,[d1.mean(),d2.mean()])-s.geo.c
        X=s.X.reshape(-1,2)[i]
        return [(round(float(x[0]%1),3),round(float(x[1]%1),3),int(cu[k])) for x,k in zip(X,i)],N
def rstart(g,rng,Ks):
    X=g.X.reshape(-1,2);r=rng.random()
    k1=Ks[rng.integers(len(Ks))]
    p=X@np.array(k1,float)
    if r<.15: return p+0.02*rng.normal(size=g.n)
    if r<.65:
        for _ in range(rng.integers(1,4)):
            a=rng.random(2);c=rng.uniform(.1,.9,2);k=np.array(Ks[rng.integers(len(Ks))])+rng.integers(-1,2,2)*(rng.random()<.3)
            sh=rng.uniform(-1,1,2);Y=np.stack([X[:,0]+sh[0]*(X[:,1]%1),X[:,1]],1)
            m=(((Y-a)%1)<c).all(1);p=np.where(m,X@k+rng.random(),p)
        return p+0.01*rng.normal(size=g.n)
    if r<.85:
        K=rng.integers(1,4);z=sum((rng.normal()+1j*rng.normal())*np.exp(2j*np.pi*(X@np.array([a,b]))) for a in range(-K,K+1) for b in range(-K,K+1));return np.angle(z)/2/np.pi
    # dipoles of atan type
    for _ in range(rng.integers(1,4)):
        a=rng.random(2);b=a+rng.uniform(-.5,.5,2)
        for x0,sg in ((a,1),(b,-1)):
            z=0
            Y=(X-x0+.5)%1-.5;p=p+sg*np.arctan2(Y[:,1],Y[:,0])/2/np.pi
    return p
def search(g,secs,rng,Ks,linv,top=6,ups=2,it=800,verbose=True):
    t0=time.time();res=[];n=0
    while time.time()-t0<secs:
        t,E=g.opt(rstart(g,rng,Ks),it);res.append((float(g.mu@E),t));n+=1
    res.sort(key=lambda o:o[0]);seen=[];out=[]
    for e,t in res:
        if any(abs(e-a)<3e-4 for a in seen): continue
        seen.append(e);v,N=g.vort(t)
        if not v and verbose and len(v)==0: print('  lin-type',round(e,5),np.round(N,3));continue
        h=g;line=[round(e,4)];x=t;EE=None
        for u in range(ups):
            h,x=h.refine(x);x,EE=h.opt(x,3000);line.append(round(float(h.mu@EE),4))
        v,N=h.vort(x);print('  ',n,line,EE if EE is None else np.round(EE,4),'N',np.round(N,3),'nv',len(v),v[:6],flush=True)
        out.append((line[-1],h,x))
        if len(out)>=top:break
    return out
def auto(v,lim=12,size=2000,secs=30,seed=0,ups=2,top=5):
    g=Geo(v);R,pl,mu=g.lp()
    if len(mu)!=2: print(v,'mu support',len(mu));return
    def rat(u):
        best=None
        for m in range(1,lim+1):
            a=u[0]/max(abs(u[0]),abs(u[1]))*m;b=u[1]/max(abs(u[0]),abs(u[1]))*m
            A=(round(a),round(b));e=abs(A[0]*u[1]-A[1]*u[0])/math.hypot(*A)/math.hypot(*u)
            if math.gcd(*A)==1 and (best is None or e*(m+1)<best[0]): best=(e*(m+1),A)
        return best[1]
    U=[rat(np.array(u)) for u,m in mu];det=abs(U[0][0]*U[1][1]-U[0][1]*U[1][0])
    # refit weights for rational directions
    K=g.K;C=np.array([[g.cost(k,np.array(u,float)) for u in U] for k in K])
    from scipy.optimize import linprog
    r=linprog([0,0,-1],A_ub=np.c_[-C,np.ones(len(K))],b_ub=np.zeros(len(K)),A_eq=[[1,1,0]],b_eq=[1],bounds=[(0,None)]*2+[(None,None)])
    m=r.x[:2];act=[k for k,c in zip(K,C) if c@m<-r.fun+1e-6]
    L=[float(g.norm(np.array(u,float))) for u in U]
    # q_i multiples of det: q1=det*s1.. need e lengths comparable: n=q1q2/det
    best=None
    for a in range(1,200):
        for b in range(1,200):
            q1,q2=det*a,det*b
            # allow smaller q if divisibility ok
            n=q1*q2/det
            if n>size: break
            sc=abs(math.log((L[0]/q1)/(L[1]/q2)))+abs(math.log(n/size))
            if best is None or sc<best[0]: best=(sc,q1,q2)
    if best is None: best=(0,det,det)
    G=Grid(g,U[0],U[1],best[1],best[2],m)
    print(v,'straight %.4f LP %.5f'%(g.straight()[0],R),'dirs',U,'mu',np.round(m,4),'game',round(-r.fun,5),'act',act,'n',G.n,'h',round(G.l1,4),round(G.l2,4),flush=True)
    Ks=[k for k,c in sorted(zip(K,C),key=lambda z:z[1]@m)[:7]]
    return G,search(G,secs,np.random.default_rng(seed),Ks,-r.fun,top=top,ups=ups)
if __name__=='__main__':
    auto(eval(sys.argv[1]),lim=int(sys.argv[6]) if len(sys.argv)>6 else 12,size=int(sys.argv[2]),secs=float(sys.argv[3]),ups=int(sys.argv[4]),seed=int(sys.argv[5]) if len(sys.argv)>5 else 0)
