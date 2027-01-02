"""Referee R9. A closed parallelizable manifold is a reading of finitely many rigid bodies: numeric check for S^7.
theta_i(v)=<J_i x,v> (octonion units) = sum_j u_ij dx_j; body (i,j) turns by arccos(u_ij) about e_3 and sits at x_j e_1.
The left-invariant form tau_1 = (R^{-1}dx)_1 of body (i,j) pulls back to u_ij dx_j, so alpha_i = sum_j tau_1^{(ij)} pulls back to theta_i."""
import numpy as np
rng=np.random.default_rng(0)
# octonion multiplication from the Fano plane
T=[(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)]
M=np.zeros((8,8,8)); M[0,np.arange(8),np.arange(8)]=1; M[np.arange(1,8),0,np.arange(1,8)]=1; M[np.arange(1,8),np.arange(1,8),0]=-1
for a,b,c in T:
    for p,q,r in ((a,b,c),(b,c,a),(c,a,b)): M[p,q,r]=1; M[q,p,r]=-1
J=[M[i].T for i in range(1,8)]
for i in range(7):
    assert np.allclose(J[i],-J[i].T) and np.allclose(J[i]@J[i],-np.eye(8))
    for k in range(i): assert np.allclose(J[i]@J[k]+J[k]@J[i],0)
def body(x):
    "rotation angles phi[i,j] and positions (x_j/1,0,0); u_ij=(J_i x)_j, halved so that arccos is smooth, positions doubled"
    u=np.array([Ji@x for Ji in J])/2; return np.arccos(u), np.tile(2*x,(7,1))
worst=9; err=0
for _ in range(2000):
    x=rng.normal(size=8); x/=np.linalg.norm(x); B=np.linalg.svd(x[None])[2][1:]    # tangent basis
    D=np.zeros((7,7)); h=1e-5
    for a,v in enumerate(B):
        f=lambda t:body((x+t*v)/np.linalg.norm(x+t*v)); ph,_=f(0); dpos=(f(h)[1]-f(-h)[1])/2/h
        D[:,a]=(np.cos(ph)*dpos).sum(1)                                           # alpha_i = sum_j (R^{-1}dx)_1
    worst=min(worst,abs(np.linalg.det(D))); err=max(err,np.abs(D-np.array([[Ji@x@v for v in B] for Ji in J])).max())
print("S^7 with 56 planar bodies: min |det(alpha_i(v_a))| = %.6f over 2000 points (should be 1), error against the octonion coframe %.1e"%(worst,err))
