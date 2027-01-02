# random check of two error bounds for turned contacts, with tilt vectors w (rotation exp(w))
import numpy as np
rng=np.random.default_rng(1); w1=w2=0.
def skew(w): return np.array([[0,-w[2],w[1]],[w[2],0,-w[0]],[-w[1],w[0],0]])
def R(w):
    t=np.linalg.norm(w)
    if t<1e-12: return np.eye(3)+skew(w)
    K=skew(w/t); return np.eye(3)+np.sin(t)*K+(1-np.cos(t))*K@K
for _ in range(200000):
    a,b=rng.normal(size=3),rng.normal(size=3); a*=rng.uniform(0,1.5)/np.linalg.norm(a); b*=rng.uniform(0,3)/np.linalg.norm(b)
    v=rng.normal(size=3); e=np.linalg.norm(R(b)@v-v-np.cross(b,v)); A,B=np.linalg.norm(a),np.linalg.norm(b); V=np.linalg.norm(v)
    w1=max(w1,e/(B*B*V/2))
    n=rng.normal(size=3); n/=np.linalg.norm(n); y0=rng.normal(size=3)*3; d=rng.normal(size=3); D=np.linalg.norm(d)
    u=y0-v+d                                    # shift; y0 is the corner seen from part i at the base pose
    true=(R(a)@n)@(u+R(b)@v); lin=n@(y0+d+np.cross(b,v))+np.cross(a,n)@y0
    bound=B*B*V/2+A*(D+B*V)+A*A/2*(np.linalg.norm(y0)+D+B*V); w2=max(w2,abs(true-lin)/bound)
print("largest share of the bound used:",w1,w2)
