import os,sys
os.environ["XLA_FLAGS"]="--xla_cpu_multi_thread_eigen=false intra_op_parallelism_threads=1"
import jax,jax.numpy as jnp,numpy as np,itertools
def L(q):
    a,b,c,d=q
    return np.array([[a,-b,-c,-d],[b,a,-d,c],[c,d,a,-b],[d,-c,b,a]],float)
E=np.eye(4);G=np.zeros((5,8,8))
G[0]=np.diag([1]*4+[-1]*4)
for i in range(4):
    l=L(E[i]);G[i+1][4:,:4]=l;G[i+1][:4,4:]=l.T
G=jnp.array(G)
D=int(sys.argv[1]);seed=int(sys.argv[2]);steps=int(sys.argv[3]);amp=float(sys.argv[4])
exps=[e for e in itertools.product(range(D+1),repeat=5) if sum(e)<=D and e[0]<=1]
deg=np.array([sum(e) for e in exps]);ex=jnp.array(exps)
def phi(x): return jnp.prod(jnp.where(ex>0,x[None,:]**jnp.maximum(ex,1),1.),axis=1)
def s(c,x):
    v=phi(x)@c; w=(v+jnp.einsum('i,ijk,k->j',x,G,v))/2
    return w/jnp.sqrt(jnp.sum(w*w)+1e-12)
def sp(c,x,e):
    return 2*jnp.sqrt(jnp.sum(jax.jvp(lambda z:s(c,z),(x,),(e,))[1]**2)+1e-12)
obj=sys.argv[5]
def F(c,X,Ev):
    if obj=="D":
        N=jax.vmap(lambda x,e:sp(c,x,e))(X,Ev); return jnp.mean(N-2/N)
    l=float(obj); Y=jnp.cos(l)*X+jnp.sin(l)*Ev
    a=jax.vmap(lambda x:s(c,x)); return jnp.mean(jnp.arccos(jnp.clip(jnp.sum(a(X)*a(Y),1),-.999999,.999999)))
VG=jax.jit(jax.value_and_grad(F));Fj=jax.jit(F)
rng=np.random.default_rng(seed)
def samp(n):
    X=rng.normal(size=(n,5));X/=np.linalg.norm(X,axis=1)[:,None]
    V=rng.normal(size=(n,5));V-=np.sum(V*X,1)[:,None]*X;V/=np.linalg.norm(V,axis=1)[:,None]
    return jnp.array(X,jnp.float32),jnp.array(V,jnp.float32)
c=rng.normal(size=(len(exps),8))*amp
if amp<1: c[0 if sum(exps[0])==0 else 0]+=np.array([1]+[0]*7)
cp=jnp.zeros((len(exps),8),jnp.float32).at[0,0].set(1.)
assert sum(exps[0])==0
c=jnp.array(c,jnp.float32)
def test(c,k=20):
    v=[float(Fj(c,*samp(20000))) for _ in range(k)];return np.mean(v),np.std(v)/k**.5
print("polar",test(cp));print("basis",len(exps),"start",test(c),"target",15*np.pi/32,flush=True)
m=jnp.zeros_like(c);u=jnp.zeros_like(c)
for t in range(1,steps+1):
    f,g=VG(c,*samp(3000));lr=0.05*(1-t/steps)+1e-3
    m=.9*m+.1*g;u=.99*u+.01*g*g
    c=c-lr*(m/(1-.9**t))/(jnp.sqrt(u/(1-.99**t))+1e-8)
    if t%(steps//6)==0: print(t,test(c),flush=True)
