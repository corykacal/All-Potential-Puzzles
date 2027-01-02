"""Independent test of rail_range / positive_width / joint corner claims.
For labels 0..k-1, the data of a device are weights of patterns (H,F) in its positive-width paths.
We compute the set of feasible rail prices by a different route: enumerate all legal threshold PATHS (sliders) and solve one LP over path weights."""
import itertools, random, numpy as np
from scipy.optimize import linprog
from trav import travel
def words(k):
    import itertools
    W=[(a,) for a in range(k)]
    for n in (3,5) if k<5 else (3,5,7):
        W+=[w for w in itertools.product(range(k),repeat=n) if all(x!=y for x,y in zip(w,w[1:]))]
    return W
def runs(p,w):
    last=2;c=0
    for x in w:
        q=p[x]
        if q==1: continue
        if q==0 and last!=0:c+=1
        last=q
    return c
# pattern entries 0 high 1 free 2 low
def reachable_patterns(k,pins):
    allp=[p for p in itertools.product((0,1,2),repeat=k) if 0 in p]
    return allp
def price_range(k,bills,W,pins):
    """LP with flow variables: weight lam_p>0 needs predecessor support. Iterative elimination done here directly on supports:
    repeat: compute maximal support of the full LP (all patterns, P variable free) ; delete unreachable; stop."""
    P=reachable_patterns(k,pins)
    A=lambda S:np.array([[runs(p,w) for p in S]+[len(w)+2] for w in W],float)
    b=np.array([bills[w] for w in W],float)
    S=P
    while True:
        M=A(S);bd=[(0,None)]*len(S)+[(0,None)]
        lo=linprog(np.r_[np.zeros(len(S)),1],A_eq=M,b_eq=b,bounds=bd,method='highs')
        if lo.status!=0: return None
        hi=linprog(np.r_[np.zeros(len(S)),-1],A_eq=M,b_eq=b,bounds=bd,method='highs')
        if pins: return lo.fun,-hi.fun,S
        sup=[]
        for i,p in enumerate(S):
            c=np.zeros(len(S)+1);c[i]=-1
            r=linprog(c,A_eq=M,b_eq=b,bounds=bd,method='highs')
            if -r.fun>1e-7: sup.append(p)
        ok={p for p in sup if 2 not in p};ch=True
        while ch:
            ch=False
            for q in sup:
                if q in ok: continue
                if any(all(x<=y for x,y in zip(p,q)) and not any(x==0 and y==2 for x,y in zip(p,q)) for p in ok): ok.add(q);ch=True
        if len(ok)==len(S): return lo.fun,-hi.fun,S
        S=[p for p in S if p in ok]
        if not S: return None
def strict(k,bills,P): return P>1e-9 and all(bills[(a,)]>3*P+1e-9 for a in range(k)) and all(bills[(a,b,a,b,a)]-bills[(a,b,a)]>2*P+1e-9 for a in range(k) for b in range(k) if a!=b)
def bill(box,P,W): return {w:(len(w)+2)*P+sum(c*travel(w,iv) for c,iv in box) for w in W}
def four(L,U,V,P):
    rows=[((0,1,2,3),2*(U-P)),((1,2,3),P-L),((0,),V-P),((1,2),V-P),((1,3),V-P),((2,3),V-P)]
    box=[(.5,[(rows[0][1],rows[0][1]+1)]*4)]
    for H,g in rows[1:]: box.append((.5,[(1+g,2+g) if a in H else (0,1) for a in range(4)]))
    return box
if __name__=='__main__':
    W=words(4)
    for L,U,V in((1,3,3),(1,3,4),(5,9,10),(2,2,5)):
        bs=[bill(four(L,U,V,L+(U-L)*t),L+(U-L)*t,W) for t in(0.0,.25,.5,.99)]
        assert all(abs(bs[0][w]-x[w])<1e-9 for x in bs for w in W)
        r=price_range(4,bs[0],W,False);print('four',L,U,V,[round(x,6) for x in r[:2]],strict(4,bs[0],L),strict(4,bs[0],U),'pins',[round(x,6) for x in price_range(4,bs[0],W,True)[:2]])
    rnd=random.Random(4);W=words(3);single=0;wide=0;n=0;pos=0;ups=0
    for _ in range(700):
        k=3;box=[]
        for i in range(rnd.randint(1,4)):
            iv=[]
            for _ in range(k):
                lo=rnd.choice([0,0,1,1,2,3]);iv.append((lo,lo+rnd.randint(1,3)))
            box.append((rnd.choice([.5,1,1.5]),iv))
        if any(all(x[1][a][0]==0 for x in box) for a in range(k)): continue
        if any(not any(x[1][a][1]<x[1][b][0] or x[1][b][1]<x[1][a][0] for x in box) for a,b in itertools.combinations(range(k),2)): continue
        P=rnd.choice([.5,1,2]);b=bill(box,P,W);r=price_range(3,b,W,False)
        assert r and r[0]-1e-6<=P<=r[1]+1e-6,(box,P,r)
        assert strict(3,b,P)
        n+=1
        if r[1]-r[0]>1e-6: wide+=1; assert r[0]<1e-6,(box,P,r)
        else: single+=1
        pr=price_range(3,b,W,True); assert pr[0]<1e-6 and pr[1]>=r[1]-1e-6
    print('three labels devices',n,'wide',wide,'single price',single)
