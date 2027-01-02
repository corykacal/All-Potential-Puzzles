"""Referee R9. Floating-point tests for B1/NOTE.md.  Samples, not proofs."""
import numpy as np
rng=np.random.default_rng(3); tau=2*np.pi
# --- A. Section 5 as written ("condition 2 with H compact") does not give the reset criterion: fibres E, a turning ellipse.
# G = T x R_{>0} x SO(2) on T x R^2, X={(y,x): x in Rot(pi y) E}, E={4u^2+v^2<1}, H={1,Rot(pi)}, N trivial, P -> T the connected double cover.
def rot(a): return np.array([[np.cos(a),-np.sin(a)],[np.sin(a),np.cos(a)]])
A=np.diag([4.,1.])
def form(y): R=rot(np.pi*y); return R@A@R.T
def lam(y,y0): # largest factor with lam*F_{y0} inside F_y, capped at 1
    L=np.linalg.cholesky(np.linalg.inv(form(y0))); return min(1.,1/np.sqrt(np.linalg.eigvalsh(L.T@form(y)@L).max()))
bad=0; smallest=1
for _ in range(200):
    y0=rng.random(); ts=np.linspace(0,1,201); path=y0+2*np.sin(tau*ts)*rng.random()+ts*rng.integers(-2,3)   # many revisits
    v=rng.normal(size=(2,200)); u=np.linalg.cholesky(np.linalg.inv(form(y0)))@(v/np.linalg.norm(v,axis=0)*np.sqrt(rng.random(200))*.999999)
    for c in path:
        l=lam(c,y0); smallest=min(smallest,l); z=l*u; bad+=int((np.einsum('ij,ik,kj->j',z,form(c),z)>=1).any())
assert bad==0 and abs(lam(.3+5,.3)-1)<1e-9
print("A: common command (y-y0, lam(y,y0), no turn) legal on all samples, smallest factor %.3f, and it depends on the reading only, so every revisit resets; yet P has no section over the circle"%smallest)
# --- B. Randomisation: X = torus minus one point, G=T^2.  Condition 2 fails, but a random constant shift wins with probability one from EACH hidden pose.
ystar,zstar=.25,.4; U=rng.random(200000); z=rng.random(50)
assert all(np.mean(np.abs((zz+U-zstar+.5)%1-.5)<1e-12)==0 for zz in z)
print("B: request y:0->1/2 through y*=1/4; for each of 50 hidden z no failure in 200000 random shifts; each fixed shift u loses at z=z*-u")
# --- C. Projective plane with one body: Boy's surface (Bryant-Kusner), reading of (position, unoriented normal) in a tube.
def boy(w):
    q=w**6+np.sqrt(5)*w**3-1
    g=np.array([-1.5*np.imag(w*(1-w**4)/q),-1.5*np.real(w*(1+w**4)/q),np.imag((1+w**6)/q)-.5]); return g/np.sum(g*g,axis=0)
def nrm(w,h=1e-6):
    a=(boy(w+h)-boy(w-h))/2/h; b=(boy(w+1j*h)-boy(w-1j*h))/2/h; n=np.cross(a,b,axis=0); m=np.linalg.norm(n,axis=0); return n/m,m
w=np.sqrt(rng.random(4000))*np.exp(1j*tau*rng.random(4000)); n,m=nrm(w); mu=m*(1+abs(w)**2)**2/4
print("C: Boy surface, smallest area factor in the round metric of RP^2: %.3f"%mu.min())
# double curve: Newton on boy(w1)=boy(w2) from separated random starts
def F(v): return boy(v[0]+1j*v[1])-boy(v[2]+1j*v[3])
found=[]
S=lambda w:np.array([2*w.real,2*w.imag,1-abs(w)**2])/(1+abs(w)**2)
for _ in range(1500):
    v=np.r_[rng.normal(size=4)*.6]
    for it in range(40):
        f=F(v); J=np.array([(F(v+e)-F(v-e))/2e-6 for e in np.eye(4)*1e-6]).T; s=np.linalg.lstsq(J,-f,rcond=None)[0]; v=v+s*min(1,.3/np.linalg.norm(s))
        if np.linalg.norm(s)<1e-11: break
    a,b=v[0]+1j*v[1],v[2]+1j*v[3]
    if np.linalg.norm(F(v))<1e-9 and abs(a)<1.01 and abs(b)<1.01 and min(np.linalg.norm(S(a)-S(b)),np.linalg.norm(S(a)+S(b)))>.05: found.append((a,b))
ang=[abs(nrm(a)[0]@nrm(b)[0]) for a,b in found]
print("C: %d double points found; largest |n.n'| there %.3f (must stay below 1: the two sheets have different normal lines)"%(len(found),max(ang)))
