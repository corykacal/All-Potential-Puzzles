from one import *
def two(n,m,P,T1,T2,K=6,D=6,mutual=True,att=True,tl=None):
    P=set(P); L=loose(n,m,P); s=S(); T=(T1,T2)
    Y=[{(v,w):s.v() for v in range(n) for w in range(t)} for t in T]
    Z=[{(u,w):s.v() for u in range(m) for w in range(t)} for t in T]
    H={(a,b):s.v() for a in range(T1) for b in range(T2)}
    if not mutual:
        for x in H.values(): s.a(x)
    nb={h:[q for q in((h[0]+1,h[1]),(h[0]-1,h[1]),(h[0],h[1]+1),(h[0],h[1]-1)) if q in H] for h in H}
    W={}
    for p in set(product(range(n),range(m))):
        v,u=p
        if p not in P and p not in L: continue
        for (a,b),h in H.items():
            lits=[Y[0][v,a],Z[0][u,a],Y[1][v,b],Z[1][u,b],h]
            if p in L: s.a(*[-x for x in lits])
            else:
                x=W[p,(a,b)]=s.v()
                for l in lits: s.a(-x,l)
                s.a(x,*[-l for l in lits])
        if p in P:
            # root and levels
            R={h:s.v() for h in H}; s.a(*R.values())
            hs=list(H)
            # at most one root, sequential
            pre=None
            for h in hs:
                if pre is not None: s.a(-R[h],-pre)
                q=s.v(); s.a(-R[h],q)
                if pre is not None: s.a(-pre,q)
                pre=q
                s.a(-R[h],W[p,h])
            lev=R
            for d in range(D):
                new={h:s.v() for h in H}
                for h in H:
                    s.a(-new[h],W[p,h]); s.a(-new[h],lev[h],*[lev[q] for q in nb[h]])
                lev=new
            for h in H: s.a(-W[p,h],lev[h])
    for (v,u) in P:
        for q in((v+1,u),(v,u+1)):
            if q in P:
                xs=[]
                for h in H:
                    x=s.v(); s.a(-x,W[(v,u),h]); s.a(-x,W[q,h]); xs.append(x)
                s.a(*xs)
    if att:
        for i in(0,1): face(s,Y[i],n,T[i],K); face(s,Z[i],m,T[i],K)
        face(s,H,T1,T2,min(K,T1*T2))
    with Cadical153(bootstrap_with=s.cl) as sol:
        if not sol.solve(): return None
        M=set(x for x in sol.get_model() if x>0)
    f=lambda X,a,b:[[1 if X[i,j] in M else 0 for j in range(b)] for i in range(a)]
    return f(Y[0],n,T1),f(Z[0],m,T1),f(Y[1],n,T2),f(Z[1],m,T2),f(H,T1,T2)
if __name__=='__main__':
    def diag(k): return (k+2,k+2,[(i,i) for i in range(1,k+1)])
    for k in(2,3,4,5):
        n,m,L=diag(k)
        for t in(2,3,4):
            for mut in(False,True):
                t0=time.time(); r=two(n,m,grid(n,m,L),t,t,mutual=mut); print('adj diag',k,t,'mutual' if mut else 'free',bool(r),round(time.time()-t0,1),flush=True)
                if r and mut: show(r)
            if r: break
