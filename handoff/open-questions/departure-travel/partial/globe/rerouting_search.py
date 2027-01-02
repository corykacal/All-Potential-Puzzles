# Random search for flow plans without a rerouting, see "A route that fails" in research/travel/frame_exact.md. Needs numpy, scipy. Arguments: seed, number of plans.
import numpy as np, itertools, random, sys
from scipy.optimize import linprog
rng=np.random.default_rng(int(sys.argv[1]))
def gen(k):
    # random x via LP with random objective mix
    n=k; p=k+2
    acc=0; parts=rng.integers(2,7); wts=rng.dirichlet(np.ones(parts)*rng.choice([.5,1,5,50]))
    x=np.zeros((n,p))
    # local cost for structure
    pts=rng.random((p,2)); ns=rng.random((n,2))
    from scipy.optimize import linear_sum_assignment
    for t in wts:
        c=rng.random((n,p))+rng.choice([0,1,3])*np.linalg.norm(ns[:,None]-pts[None],axis=2)
        i,j=linear_sum_assignment(c); x[i,j]+=t
    return x
def feas(x,r_p,r_n):
    # z in [0,2x], sum_j z_ji = 1 - r_p[i] ; sum_i z_ji = 1 + r_n[j]
    n,p=x.shape
    Aeq=[];beq=[]
    for i in range(p):
        a=np.zeros((n,p));a[:,i]=1;Aeq.append(a.ravel());beq.append(1-r_p[i])
    for j in range(n):
        a=np.zeros((n,p));a[j]=1;Aeq.append(a.ravel());beq.append(1+r_n[j])
    res=linprog(np.zeros(n*p),A_eq=np.array(Aeq),b_eq=beq,bounds=[(0,2*v+1e-9) for v in x.ravel()],method='highs')
    return res.status==0
from collections import Counter
C=Counter()
for it in range(int(sys.argv[2])):
    k=int(rng.integers(1,6)); x=gen(k); n,p=x.shape
    ok=None
    V=[('p',i) for i in range(p)]+[('n',j) for j in range(n)]
    def vec(roots,src=None):
        rp=np.zeros(p);rn=np.zeros(n)
        for t,i in roots: (rp if t=='p' else rn)[i]+=1
        if src: (rp if src[0]=='p' else rn)[src[1]]-=1
        return rp,rn
    for c in itertools.combinations(V[:p],2):
        if feas(x,*vec(c)): ok='pair';break
    if not ok:
        for c in itertools.combinations_with_replacement(V,2):
            if feas(x,*vec(c)): ok='pairany';break
    if not ok:
        for c in itertools.combinations(V[:p],3):
            for s in V[p:]:
                if feas(x,*vec(c,s)): ok='star';break
            if ok:break
    C[(k,ok)]+=1
    if ok is None: print(k,np.round(x,3))
print(sorted(C.items()))
