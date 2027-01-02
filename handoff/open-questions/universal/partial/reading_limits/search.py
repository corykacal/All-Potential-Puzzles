"""Search for a map K -> SE(3)^n on which d fixed combinations of the left-invariant forms give a coframe."""
import os,sys,time
os.environ["XLA_FLAGS"]="--xla_cpu_multi_thread_eigen=false intra_op_parallelism_threads=1"
import jax,jax.numpy as jnp,numpy as np
jax.config.update("jax_enable_x64",True)
def qm(a,b):
    return jnp.array([a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
      a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]])
cj=lambda a:a*jnp.array([1,-1,-1,-1.])
def rotT(q,v): return qm(cj(q),qm(jnp.concatenate([jnp.zeros(1),v]),q))[1:]
def torus(d,k=1):
    import itertools
    ks=[w for w in itertools.product(range(-k,k+1),repeat=d) if w>tuple([0]*d)]
    W=jnp.array(ks,float)
    feat=lambda x:jnp.concatenate([jnp.ones(1),jnp.cos(W@x),jnp.sin(W@x)])
    return dict(d=d,amb=d,feat=feat,frame=lambda x:jnp.eye(d),sample=lambda r,N:r.uniform(0,2*np.pi,(N,d)))
def lens(p,q,deg):
    ab=[(a,b) for a in range(-deg,deg+1) for b in range(-deg,deg+1) if abs(a)+abs(b)<=deg and (a+q*b)%p==0 and (a,b)>(0,0)]
    def pw(z,a): return z**a if a>=0 else jnp.conj(z)**(-a)
    def feat(x):
        z,w=x[0]+1j*x[1],x[2]+1j*x[3]; h=x[0]**2+x[1]**2-x[2]**2-x[3]**2
        m=[pw(z,a)*pw(w,b) for a,b in ab]
        r=jnp.array([jnp.real(t) for t in m]+[jnp.imag(t) for t in m])
        return jnp.concatenate([jnp.array([1.,h,h*h]),r,h*r])
    I=jnp.eye(4)
    frame=lambda x:jnp.stack([qm(x,I[i]) for i in (1,2,3)])
    def sample(r,N):
        v=r.normal(size=(N,4)); return v/np.linalg.norm(v,axis=1,keepdims=True)
    return dict(d=3,amb=4,feat=feat,frame=frame,sample=sample)
def s2s1():
    def feat(x):
        c=x[:3]; t=x[3]; a=jnp.concatenate([jnp.ones(1),c,jnp.array([c[0]*c[1],c[1]*c[2],c[0]*c[2],c[0]**2,c[1]**2])])
        return jnp.concatenate([a,a*jnp.cos(t),a*jnp.sin(t),a*jnp.cos(2*t),a*jnp.sin(2*t)])
    def frame(x):
        c=x[:3]; return jnp.concatenate([jnp.eye(3)-jnp.outer(c,c),c[:,None]],1)
    def sample(r,N):
        v=r.normal(size=(N,3)); v/=np.linalg.norm(v,axis=1,keepdims=True); return np.concatenate([v,r.uniform(0,2*np.pi,(N,1))],1)
    return dict(d=3,amb=4,feat=feat,frame=frame,sample=sample)
def build(K,n,base=None):
    m=K['feat'](jnp.array(K['sample'](np.random.default_rng(0),1)[0])).shape[0]
    def b(par,x):
        f=K['feat'](x); y=par['A']@f
        q=y[:4*n].reshape(n,4); q=q/jnp.sqrt((q**2).sum(1,keepdims=True)+1e-12)
        if base is not None: q=jnp.stack([qm(q[i],base(x,i)) for i in range(n)])
        return q,y[4*n:].reshape(n,3)
    def mat(par,x):
        E=K['frame'](x)
        q,_=b(par,x)
        def one(e):
            _,(dq,dx)=jax.jvp(lambda z:b(par,z),(x,),(e,))
            w=jnp.stack([2*qm(cj(q[i]),dq[i])[1:] for i in range(n)]); u=jnp.stack([rotT(q[i],dx[i]) for i in range(n)])
            return jnp.concatenate([w.ravel(),u.ravel()])
        return jax.vmap(one)(E)
    def val(par,x):
        Q,_=jnp.linalg.qr(par['L'].T)
        M=mat(par,x); D=M@Q
        return jnp.linalg.det(D)/(1e-9+jnp.sqrt((M**2).sum())**K['d'])
    return m,b,val
def run(K,n,seed,steps=4000,N=1500,base=None,lr=.01,T=60.,quiet=True):
    r=np.random.default_rng(seed); m,b,val=build(K,n,base); d=K['d']
    par=dict(A=jnp.array(r.normal(size=(7*n,m))*.5),L=jnp.array(r.normal(size=(d,6*n))))
    # start with the right sign
    vv=jax.jit(jax.vmap(val,(None,0)))
    def loss(par,X,s):
        v=jax.vmap(val,(None,0))(par,X); return jax.nn.logsumexp(-s*v)/s
    g=jax.jit(jax.value_and_grad(loss))
    mo=jax.tree.map(jnp.zeros_like,par); ve=jax.tree.map(jnp.zeros_like,par); best=-1
    X=jnp.array(K['sample'](r,N))
    for t in range(1,steps+1):
        if t%20==0:
            Y=jnp.array(K['sample'](r,N)); v=np.array(vv(par,Y)); keep=np.argsort(v)[:N//3]
            X=jnp.concatenate([Y[keep],X[:N//3],jnp.array(K['sample'](r,N-2*(N//3)))])
        s=T*(1+40*t/steps)
        l,G=g(par,X,s)
        mo=jax.tree.map(lambda a,c:.9*a+.1*c,mo,G); ve=jax.tree.map(lambda a,c:.999*a+.001*c*c,ve,G)
        par=jax.tree.map(lambda p,a,c:p-lr*(1-.9*t/steps)*(a/(1-.9**t))/(jnp.sqrt(c/(1-.999**t))+1e-10),par,mo,ve)
        if t%1000==0:
            v=np.array(vv(par,jnp.array(K['sample'](r,40000)))); best=v.min()
            if not quiet: print('  step',t,'min',v.min(),'median',np.median(v),flush=True)
            if t>=2000 and v.min()<-.02: break
    return best,par,b,vv
if __name__=="__main__":
    C={'T2':(torus(2,1),1),'T3_1':(torus(3,1),1),'T3_2':(torus(3,1),2),'S3_1':(lens(1,0,3),1),'S3_2':(lens(1,0,2),2),'RP3_1':(lens(2,1,2),1),
       'L31_2':(lens(3,1,3),2),'L31_1':(lens(3,1,3),1),'L52_2':(lens(5,2,4),2),'S2S1_1':(s2s1(),1),'S2S1_2':(s2s1(),2),'T4_1':(torus(4,1),1)}
    for name in sys.argv[2:]:
        K,n=C[name]
        for s in range(int(sys.argv[1])):
            t=time.time(); best,par,b,vv=run(K,n,s)
            print(name,'bodies',n,'seed',s,'min det',round(float(best),5),'time',round(time.time()-t),flush=True)
            if best>0:
                np.savez(f'{name}_{s}.npz',A=np.array(par['A']),L=np.array(par['L'])); break
