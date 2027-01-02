"""Box readings: own cost by threshold dynamic program; ranks, lengths, five pass example, rail pairs."""
import itertools, random
from fractions import Fraction as F
import numpy as np
def runs(pat,w):
    """pat letter->'H','N','L'; number of H runs after dropping N"""
    last='L';c=0
    for x in w:
        p=pat[x]
        if p=='N': continue
        if p=='H' and last!='H': c+=1
        last=p
    return c
def words(k,n):
    return [w for w in itertools.product(range(k),repeat=n) if all(a!=b for a,b in zip(w,w[1:]))]
def rank_mod(rows,p=1000003):
    M=np.array(rows,dtype=np.int64)%p; r=0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; M[[r,i]]=M[[i,r]]; M[r]=M[r]*pow(int(M[r,c]),p-2,p)%p
        o=np.nonzero(M[:,c])[0]
        for j in o:
            if j!=r: M[j]=(M[j]-M[j,c]*M[r])%p
        r+=1
        if r==M.shape[0]: break
    return r
for k in(1,2,3,4,5):
    pats=[p for p in itertools.product('HNL',repeat=k) if 'H' in p]
    D=k*(k+3)*2**k//8; Lm=1 if k==1 else max(5,k+1+k%2); res=[]
    for cubes in(0,1):
        # cube columns: an interval [2,3],[1,2],[0,1]: threshold 1..2 gives pattern, 0..1 gives non-L all H, rest N
        def col(p,w): 
            v=runs(p,w)
            if cubes: v+=runs(['N' if x=='L' else 'H' for x in p],w)
            return v
        rows=[];out=[]
        for n in range(1,Lm+3,2):
            ws=words(k,n)
            if len(ws)>2500: ws=random.Random(1).sample(ws,2500)
            rows+=[[col(p,w) for p in pats]+[len(w)+2] for w in ws]
            out.append((n,rank_mod([r[:-1] for r in rows]),rank_mod(rows)))
        res.append(out)
    print('k',k,'D',D,'length',Lm,'(len,rank,rank with rail column)',res)
def travel(w,ivs):
    """least travel 0->samples->0 over interval endpoints, dynamic program"""
    pts=sorted({0}|{x for iv in ivs for x in iv}); cost={0:0}
    for a in w:
        lo,hi=ivs[a]; cost={p:min(c+abs(p-q) for q,c in cost.items()) for p in pts if lo<=p<=hi}
    return min(c+p for p,c in cost.items())
def T(w,box,P=1,price=None): return (len(w)+2)*P+sum((price[i] if price else 1)*travel(w,iv) for i,iv in enumerate(box))
L=[((1,2),(3,4)),((2,3),(0,1)),((0,1),(2,3)),((1,2),(1,2))];R=[((1,2),(3,4)),((3,4),(0,4)),((0,4),(3,4)),((0,4),(0,4))]
print([(T(w,L),T(w,R)) for w in((0,),(1,),(0,1,0),(1,0,1),(0,1,0,1,0))])
# rail pairs: closed interval formula against random devices and against LP feasibility
def rp(b):
    A,B,X,Y,Z=map(F,b); al=(Z-Y)/2;be=(Z-2*X+Y)/2;g=A+B-X+al;u=A-g-al;v=B-g-be
    return al,be,g,u,v
def feas(b,P,pos=False):
    al,be,g,u,v=rp(b); A,B=b[0],b[1]
    if u<0 or v<0: return False
    M=min(g/2,al,be);D=min(F(A)/3,F(B)/3,(al+be)/2)
    ok=0<P<=M and P<D
    if pos: 
        a,bb=al-P,be-P
        ok=ok and not(a>0 and u<=0) and not(bb>0 and v<=0)
    return ok
W=[(0,),(1,),(0,1,0),(1,0,1),(0,1,0,1,0)]
rnd=random.Random(7);n=0
def bills(box,P,pr): return [T(w,box,P,pr) for w in W]
for _ in range(20000):
    k=rnd.randint(1,4); box=[];pos=rnd.random()<.5
    for i in range(k):
        ivs=[]
        for _ in 'AB':
            lo=rnd.randint(0,4); ivs.append((lo,lo+rnd.randint(1 if pos else 0,3)))
        box.append(tuple(ivs))
    if not any(a[1]<b[0] or b[1]<a[0] for a,b in box): continue
    if not any(a[0]>0 for a,b in box) or not any(b[0]>0 for a,b in box): continue
    P=F(rnd.randint(1,6),2); pr=[F(rnd.randint(1,6),2) for _ in box]; b=bills(box,P,pr)
    assert feas(b,P,pos),(box,P,b); n+=1
    # reconstruct at another price and compare bills incl. longer words
    al,be,g,u,v=rp(b)
    P2=F(rnd.randint(1,12),4)
    if feas(b,P2):
        c,a,bb=g-2*P2,al-P2,be-P2
        nb=[((( c+u+a)/2,(c+u+a)/2+1),(c/2,(c+u)/2)),((F(0),v/2),((v+bb)/2,(v+bb)/2+1))]
        for w in W+[(1,0,1,0,1),(0,1)*3+(0,)]: assert T(w,nb,P2)==T(w,box,P,pr),(box,P,pr,P2,w)
        assert nb[0][0][0]>0 and nb[1][1][0]+nb[0][1][0]>0
        assert any(x[1]<y[0] or y[1]<x[0] for x,y in nb)
        if feas(b,P2,True): pass
print('rail pairs ok',n)
