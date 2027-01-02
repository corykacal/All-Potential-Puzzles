# r=2 hidden bars with a mutual rule H. m posts on a diagonal, free lines between them, contacts intervals.
from one import *
import sys
def star(m,T1,T2,D,full=False,pairs=None):
    s=S(); H={(a,b):s.v() for a in range(T1) for b in range(T2)}
    if full:
        for x in H.values(): s.a(x)
    T=(T1,T2)
    def interval(t):
        x=[s.v() for _ in range(t)]
        for a in range(t):
            for c in range(a+2,t):
                for b in range(a+1,c): s.a(-x[a],-x[c],x[b])
        return x
    I=[[interval(t) for t in T] for _ in range(m)]; J=[[interval(t) for t in T] for _ in range(m)]
    nb={h:[q for q in((h[0]+1,h[1]),(h[0]-1,h[1]),(h[0],h[1]+1),(h[0],h[1]-1)) if q in H] for h in H}
    hs=list(H)
    def conn(lits_of):
        W={}
        for h in hs:
            ls=lits_of(h); x=W[h]=s.v()
            for l in ls: s.a(-x,l)
            s.a(x,*[-l for l in ls])
        R={h:s.v() for h in hs}; s.a(*R.values()); pre=None
        for h in hs:
            if pre is not None: s.a(-R[h],-pre)
            q=s.v(); s.a(-R[h],q)
            if pre is not None: s.a(-pre,q)
            pre=q; s.a(-R[h],W[h])
        lev=R
        for d in range(D):
            new={h:s.v() for h in hs}
            for h in hs:
                s.a(-new[h],W[h]); s.a(-new[h],lev[h],*[lev[q] for q in nb[h]])
            lev=new
        for h in hs: s.a(-W[h],lev[h])
    conn(lambda h:[H[h]])
    for k in range(m):
        conn(lambda h:[H[h],I[k][0][h[0]],I[k][1][h[1]]]); conn(lambda h:[H[h],J[k][0][h[0]],J[k][1][h[1]]])
        for l in range(m):
            f=lambda h:[H[h],I[k][0][h[0]],I[k][1][h[1]],J[l][0][h[0]],J[l][1][h[1]]]
            if k==l or (pairs and (k,l) in pairs):
                for h in hs: s.a(*[-x for x in f(h)])
            else: conn(f)
    # hole free: closed cells of H attached
    face(s,H,T1,T2,T1+T2)
    with Cadical153(bootstrap_with=s.cl) as sol:
        if not sol.solve(): return None
        M=set(x for x in sol.get_model() if x>0)
    g=lambda X:''.join('#.'[x in M] for x in X)
    return dict(H=[''.join('#.'[H[a,b] in M] for b in range(T2)) for a in range(T1)],I=[(g(i[0]),g(i[1])) for i in I],J=[(g(i[0]),g(i[1])) for i in J])
if __name__=='__main__':
    for m,T,D in((4,2,4),(5,3,6),(5,4,8),(5,5,9),(6,5,9)):
        t=time.time(); r=star(m,T,T,D); print(m,T,D,bool(r),round(time.time()-t,1),flush=True)
        if r: print('\n'.join(r['H'])); print('I',r['I']); print('J',r['J'],flush=True)
