"""Referee R9. Smallest instance of the construction 'finite smooth cover => reading' with a deck involution that is only piecewise smooth.
P0 = circle, tau = psi o (half turn) o psi^{-1} with psi piecewise linear, K = P0/tau.  Group G = Aff^+(6), left multiplication on itself.
x(y) = iota(phi(p),phi(tau p)), iota(u,v)=(u+v,(u-v)(u-v)^T) invariant under the swap; frame R(p) = (d iota o (A(p)+A(tau p)), unit normal)."""
import numpy as np
rng=np.random.default_rng(2)
kx=np.array([0,.13,.31,.5,.77,1.]); ky=np.array([0,.22,.36,.47,.81,1.])
psi=lambda t:np.interp(t%1,kx,ky)+np.floor(t); inv=lambda t:np.interp(t%1,ky,kx)+np.floor(t)
tau=lambda p:psi(inv(p)+.5)
ph=lambda p:np.array([np.cos(2*np.pi*p),np.sin(2*np.pi*p)])
def A(p): c,s=ph(p); return np.array([[-s,c],[c,s]])           # columns: unit tangent, unit normal
def sym(a,b): return np.array([a[0]*b[0],(a[0]*b[1]+a[1]*b[0])/np.sqrt(2),a[1]*b[1]])
def iota(u,v): a=u-v; return np.r_[u+v,sym(a,a)]
def diota(u,v):
    a=u-v; M=np.zeros((5,4))
    for i,e in enumerate(np.eye(2)): M[:,i]=np.r_[e,2*sym(a,e)]; M[:,2+i]=np.r_[e,-2*sym(a,e)]
    return M
def bt(p):
    u,v=ph(p),ph(tau(p)); M=diota(u,v)@np.block([[A(p),np.zeros((2,2))],[np.zeros((2,2)),A(tau(p))]])
    n=np.array([np.linalg.det(np.c_[M,e]) for e in np.eye(5)]); n/=np.linalg.norm(n)   # continuous normal, flips under the swap since det does
    g=np.zeros((7,7)); g[:5,:4]=M; g[:5,4]=n; g[5,5]=1; g[:5,6]=iota(u,v); g[6,6]=1; return g   # positive determinant
assert abs(tau(tau(.2))-1.2)<1e-12
h=np.eye(7); h[:4,:4]=np.kron([[0,1],[1,0]],np.eye(2))
B0,B1=bt(.2),bt(tau(.2)); D=np.linalg.inv(B0)@B1; print("group element relating the two sheets is the same for all p:",np.allclose(D,np.linalg.inv(bt(.57))@bt(tau(.57))),"; it swaps the sheets:",np.allclose(D[:4,:4],h[:4,:4]),"; det",round(np.linalg.det(D)))
ps=np.linspace(0,1,4001)[:-1]; G=np.array([bt(p) for p in ps]); GI=np.linalg.inv(G); n=len(ps)
alpha=lambda M:M[...,0,6]                                         # first coordinate of the translation part = tangent of sheet one
worst=9
for i in range(0,n,7):
    for d in (1,2,5,20,60): worst=min(worst,abs(alpha(GI[(i+d)%n]@G[i]))/(d/n))
print("strong transversality: min |alpha(g(p')^{-1}g(p))|/|p-p'| = %.3f for 0<|p-p'|<=0.015"%worst)
eps=.02; fails=0; tests=0
for _ in range(3000):
    i=rng.integers(n); S=rng.normal(size=(6,7)); S[0,6]=0; S*=eps/np.linalg.norm(S)*rng.random(); s=np.eye(7); s[:6]+=S   # s in Sigma: alpha(s-1)=0
    M=GI@(G[i]@s); near=np.linalg.norm(M-np.eye(7),axis=(1,2))<2.5*eps; near[i]=False; tests+=near.sum(); f=alpha(M[near]); fails+=int((np.abs(f)<1e-9).sum())
    idx=(np.where(near)[0]-i+n//2)%n-n//2; sg=np.sign(f*idx); fails+=int(len(set(sg))>1)
print("tube test: %d nearby pairs, second representation found: %d"%(tests,fails))
far=min(np.linalg.norm(GI[(i+d)%n]@G[i]-np.eye(7)) for i in range(0,n,40) for d in range(60,n-60,20)); print("distance of g(p')^{-1}g(p) from 1 for far p': at least %.3f"%far)
