# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools, sys, time
import numpy as np
def setup(N):
    T=np.uint64 if N==6 else np.uint32
    full=(1<<(1<<N))-1
    LO=[sum(1<<x for x in range(1<<N) if not x>>i&1) for i in range(N)]
    rules=[]
    for w in (2,3):
        for P in itertools.combinations(range(N),w):
            for v in itertools.product((0,1),repeat=w):
                if not any(v): continue      # keeps the start 0
                m=sum(1<<x for x in range(1<<N) if all(x>>i&1==a for i,a in zip(P,v)))
                rules.append((P,v,m))
    return T,full,LO,rules
def ecc(A,N,LO,T,cap=200):
    """A array of allowed masks containing bit 0. returns eccentricity of 0 and last frontier"""
    R=np.ones_like(A); k=np.zeros(A.shape,np.int16); last=R.copy()
    sh=[T(1<<i) for i in range(N)]; lo=[T(m) for m in LO]
    for lev in range(1,cap):
        S=R.copy()
        for i in range(N):
            S|=((R&lo[i])<<sh[i])|((R>>sh[i])&lo[i])
        S&=A
        new=S&~R
        ch=new!=0
        if not ch.any(): break
        k[ch]=lev; last[ch]=new[ch]; R=S
    return k,last,R
def climb(N,M,seconds,seed=0):
    T,full,LO,rules=setup(N); rng=np.random.default_rng(seed)
    K=np.array([m for _,_,m in rules],dtype=T); C=len(K); F=T(full)
    best=(-1,); bestF=None; t0=time.time(); it=0
    while time.time()-t0<seconds:
        cur=list(rng.choice(C,M,replace=False)); curv=(-1,0); tabu={}; stall=0; step=0
        while stall<60 and time.time()-t0<seconds:
            step+=1; it+=1
            # all swaps
            rest=np.empty((M,),dtype=T)
            for j in range(M):
                a=F
                for l in range(M):
                    if l!=j: a=a&~K[cur[l]]
                rest[j]=a
            A=(rest[:,None]&~K[None,:]).ravel()
            k,last,R=ecc(A,N,LO,T)
            # score distance then fewer reachable
            sc=k.astype(np.int64)*1000-np.bitwise_count(R).astype(np.int64)*0-np.bitwise_count(last).astype(np.int64)*3+rng.integers(0,3,len(A))
            sc=sc.reshape(M,C)
            for (c,u) in list(tabu.items()):
                if u<step: del tabu[c]
                else:
                    col=sc[:,c]; kk=k.reshape(M,C)[:,c]
                    col[kk<=curbest]=-10**9
            for c in cur: sc[:,c]=-10**9
            p=int(sc.argmax()); j,c=divmod(p,C)
            val=int(k.reshape(M,C)[j,c])
            out=cur[j]; cur[j]=c; tabu[out]=step+int(rng.integers(5,12))
            if step==1: curbest=val
            if val>curbest: curbest=val; stall=0
            else: stall+=1
            if val>best[0]:
                best=(val,); bestF=list(cur)
    return best[0],[ (rules[c][0],rules[c][1]) for c in bestF],it
if __name__=='__main__':
    N=int(sys.argv[1]); sec=float(sys.argv[2])
    for M in range(int(sys.argv[3]),int(sys.argv[4])+1):
        v,f,it=climb(N,M,sec)
        print(N,M,v,it,f,flush=True)
