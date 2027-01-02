import sys, time, random
sys.path.insert(0,'/home/user/swarm/o_movers/lab')
from fractions import Fraction as F
from one_body import *

def cells(P):
    """closed convex cells (vertex lists in pose space) of the allowed set before the windows are opened; label"""
    out=[]
    for p,q in graph_segments(P):
        out.append((('floor',),[pose(P,p,(0,0),F(0)),pose(P,q,(0,0),F(0))]))
    one=F(1)
    for j in range(P.m+1):
        b=P.b[j]
        # graph segments cut at all knots lie in the disc iff both ends and the middle do
        for p,q in graph_segments(P):
            mid=((p[0]+q[0])/2,(p[1]+q[1])/2)
            if in_disc(P,j,mid):
                out.append((('wall',j,p,q),[pose(P,p,(0,0),F(0)),pose(P,q,(0,0),F(0)),pose(P,q,b,one),pose(P,p,b,one)]))
        for i in range(len(P.knots)-1):
            (x0,y0),(x1,y1)=P.knots[i],P.knots[i+1]
            out.append((('cap',j),[pose(P,X,b,one) for X in ((x0,-P.H),(x1,-P.H),(x1,y1),(x0,y0))]))
            if ear_of(P,i) in P.sets[j]:
                out.append((('cap',j),[pose(P,X,b,one) for X in ((x0,y0),(x1,y1),(x1,P.top),(x0,P.top))]))
    return out

def meets(f,cell):
    """does the open convex set blocked by f meet the convex cell?  exact; returns clipped polygon or None"""
    poly=cell
    for a,c in f.ineqs:
        # a.seen(xi) is linear in xi: evaluate at vertices and clip
        g=lambda xi:dot(a,seen(xi,f.station))-c
        if len(poly)==0: return None
        out=[]
        m=len(poly)
        for i in range(m):
            p,q=poly[i],poly[(i+1)%m]
            u,v=g(p),g(q)
            if u>=0: out.append(p)
            if (u>0>v) or (u<0<v):
                t=u/(u-v); out.append(tuple(x+t*(y-x) for x,y in zip(p,q)))
        poly=out
    if not poly: return None
    k=len(poly); cen=tuple(sum(p[i] for p in poly)/k for i in range(6))
    return poly if blocked(f,cen) else None

if __name__=='__main__':
    for g,w in [(1,[()]),(1,[(1,1)]),(1,[(1,1,-1)]),(2,[(1,2,-1,-2)])]:
        n,sets=subsets(g,w); P=plan(n,sets); fs=fields(P); C=cells(P)
        t=time.time(); bad=0; win=0; tests=0
        # precompute seen at each station for speed
        for f in fs:
            for lab,c in C:
                tests+=1
                r=meets(f,c)
                if r:
                    if f.kind[0]=='window' and lab[0]=='wall' and lab[1]==f.kind[1]:
                        win+=1
                        # clipped polygon must lie in the relative interior of the wall: height in (0,1)
                        assert all(0<v[2]<1 for v in r)
                        p,q=lab[2],lab[3]
                        for v in r: assert min(p[0],q[0])<v[0]<max(p[0],q[0])
                    else: bad+=1; print('BAD',f.kind,lab)
        print('ears',P.n,'pages',P.m+1,'fields',len(fs),'cells',len(C),'tests',tests,'bad',bad,'windows',win,'expected',sum(len(s) for s in P.sets),round(time.time()-t,2),'s')
