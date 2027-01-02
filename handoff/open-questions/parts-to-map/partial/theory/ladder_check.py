"""Checks of parts_to_map.md on random small puzzles with boxes in the plane, exact whole numbers.
1. components do not change for gaps below 1/(2(n+1)).  2. they change only at fractions W/(2m), m<=n+1.
3. two positions in one room are joined by at most n group slides per axis (legal all the way)."""
import random, itertools, sys
from math import lcm
def close(d):
    n=len(d)
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if d[i][k]+d[k][j]<d[i][j]: d[i][j]=d[i][k]+d[k][j]
    return all(d[i][i]>=0 for i in range(n))
INF=10**9
def rooms(parts,E,S):
    "every box [lo,hi] becomes [S lo+E, S hi-E]. returns list of closed bounds (2 axes)"
    n=len(parts); obs=[]
    for i in range(n):
        for j in range(i+1,n):
            for a in parts[i]:
                for b in parts[j]:
                    obs.append((i,j,[(S*(a[k]-b[k+2])+2*E,S*(a[k+2]-b[k])-2*E) for k in (0,1)]))
    out=set()
    def go(q,D):
        if q==len(obs): out.add(tuple(tuple(map(tuple,d)) for d in D)); return
        i,j,o=obs[q]
        for k in (0,1):
            # u=t_j-t_i : u<=lo  or u>=hi ; d[i][j] bounds t_j-t_i
            if D[k][i][j]<=o[k][0] or -D[k][j][i]>=o[k][1]: return go(q+1,D)
        if any(o[k][0]>=o[k][1] for k in (0,1)): return go(q+1,D)
        for k in (0,1):
            for a,b,c in ((i,j,o[k][0]),(j,i,-o[k][1])):
                d=[r[:] for r in D[k]]
                if c<d[a][b]:
                    d[a][b]=c
                    if not close(d): continue
                go(q+1,[d if kk==k else D[kk] for kk in (0,1)])
    Z=[[0 if i==j else INF for j in range(n)] for i in range(n)]
    go(0,[Z,[r[:] for r in Z]])
    return list(out)
def meet(a,b):
    for k in (0,1):
        d=[[min(x,y) for x,y in zip(r,s)] for r,s in zip(a[k],b[k])]
        if not close(d): return False
    return True
def comps(R):
    p=list(range(len(R)))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for i in range(len(R)):
        for j in range(i):
            if f(i)!=f(j) and meet(R[i],R[j]): p[f(i)]=f(j)
    return len({f(i) for i in range(len(R))})
def maximal(cells):
    "all maximal boxes of a set of unit cells"
    xs=range(min(c[0] for c in cells),max(c[0] for c in cells)+2); ys=range(min(c[1] for c in cells),max(c[1] for c in cells)+2)
    B=[(x0,y0,x1,y1) for x0 in xs for x1 in xs if x0<x1 for y0 in ys for y1 in ys if y0<y1 and all((x,y) in cells for x in range(x0,x1) for y in range(y0,y1))]
    return [b for b in B if not any(c!=b and c[0]<=b[0] and c[1]<=b[1] and c[2]>=b[2] and c[3]>=b[3] for c in B)]
def puzzle(rng,n):
    w,h=rng.choice([(3,3),(4,2),(4,3)]); W=9
    hole={(x,y) for x in range(w) for y in range(h) if rng.random()<.8}
    frame=[(-W,-W,0,W),(w,-W,W,W),(-W,-W,W,0),(-W,h,W,W)]+maximal({(x,y) for x in range(w) for y in range(h)}-hole) if len(hole)<w*h else [(-W,-W,0,W),(w,-W,W,W),(-W,-W,W,0),(-W,h,W,W)]
    # blocks touching the frame: extend to the frame so that no slit opens
    frame=[tuple(v if 0<v<(w if k%2==0 else h) else (-W if v<=0 else W) if (k<2 and v<=0) or (k>=2 and v>=(w if k%2==0 else h)) else v for k,v in enumerate(b)) if b[0]>=0 and b[1]>=0 and b[2]<=w and b[3]<=h else b for b in frame]
    shapes=[{(0,0)},{(0,0),(1,0)},{(0,0),(0,1)},{(0,0),(1,0),(0,1)},{(0,0),(1,0),(1,1)}]
    return [frame]+[maximal(rng.choice(shapes)) for _ in range(n)]
if __name__=='__main__':
    rng=random.Random(5); changes=0; total=0; done=0; import time; t0=time.time(); vals={}
    for it in range(10**6):
        if time.time()-t0>int(sys.argv[1]): break
        n=rng.choice([1,2,2,2,3])
        P=puzzle(rng,n)
        if sum(len(P[i])*len(P[j]) for i in range(n+1) for j in range(i))>(17 if n==3 else 24): continue
        done+=1; S=2*lcm(*range(1,n+2))*2     # e=E/S ; E=S/(2m)*W are even steps
        crit={S*W//(2*m) for m in range(1,n+2) for W in range(1,2*m)}   # up to e<1/2
        lim=S//(2*(n+1)); prev=None
        last=None
        for E in range(0,S//2 if n<3 else lim+2):
            if E not in crit and E+1 not in crit and E not in (0,lim-1): continue
            if E>lim+1 and n>1 and E>S//4+1: continue
            R=rooms(P,E,S); c=comps(R)
            if E<lim and last is not None: assert c==last,(P,E,S,c,last)
            if last is not None and c!=last:
                assert E in crit,(P,E,S); changes+=1; from fractions import Fraction as F; vals[F(E,S)]=vals.get(F(E,S),0)+1
            last=c; total+=1
            # slides in a room
            if R and E in (0,lim):
                r=rng.choice(R); m=n+1
                for k in (0,1):
                    def pt():
                        o=list(range(m)); rng.shuffle(o); d=[list(q) for q in r[k]]; x=[0]*m
                        for i in range(1,m):
                            lo,hi=-d[i][0],d[0][i]
                            if lo<-10**8 or hi>10**8: return None
                            v=rng.randint(lo,hi); d[0][i]=v; d[i][0]=-v; close(d); x[i]=v
                        return x
                    x,y=pt(),pt()
                    if x is None or y is None: continue
                    def inside(z): return all(z[j]-z[i]<=r[k][i][j] for i in range(m) for j in range(m))
                    assert inside(x) and inside(y)
                    moves=0
                    top=[max(a,b) for a,b in zip(x,y)]
                    for s,g in ((x,y),(y,x)):
                        cur=None
                        for a in sorted({b-c for b,c in zip(g,s) if b>c}|{0},reverse=True):
                            z=[max(p,q-a) for p,q in zip(s,g)]; assert inside(z)
                            if cur is not None:
                                dd={u-v for u,v in zip(z,cur)}; assert len(dd-{0})<=1; moves+=z!=cur
                            cur=z
                        assert cur==top
                    assert moves<=n
    print('puzzles',done,'maps',total,'changes',changes,{str(k):v for k,v in sorted(vals.items())})
