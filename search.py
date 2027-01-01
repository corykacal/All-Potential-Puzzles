"""Exhaustive, symmetry-reduced search of radial disentanglement frames.
Python 3.10+. No third-party dependency for design, search or motion bounds.
Angles in radians, lengths in millimeters. See README for model and limits.
"""
from dataclasses import dataclass
from itertools import combinations
from collections import Counter
from math import pi, asin, sqrt, cos, sin, hypot, degrees, inf
from pathlib import Path
import argparse, csv, json

TAU=2*pi

@dataclass(frozen=True)
class Model:
    rails: int
    sectors: int
    pitch: float=22.
    d: float=8.
    gap: float=4.8
    base: float=3.5   # distance from tube centerline to flat bed
    @property
    def angle(self): return TAU/self.sectors
    @property
    def L(self): return self.rails*self.pitch/2
    @property
    def h(self): return (self.gap+self.d)/2
    @property
    def offset(self): return self.L-sqrt(self.L**2-self.h**2)
    @property
    def outer(self): return self.rails*self.pitch
    @property
    def periphery(self): return self.cell(self.rails-1,0)
    @property
    def end(self): return (self.rails-1)*self.sectors+1
    def cell(self,k,j):
        if k==0: return 0
        if k==self.rails: return self.end
        return (k-1)*self.sectors+(j%self.sectors)+1
    def band(self,u):
        return 0 if not u else (u-1)//self.sectors+1
    def pose(self,k,j): return ((k+.5)*self.pitch, (j+.5)*self.angle)
    def check(self):
        if not (self.rails>=2 and 3<=self.sectors<=6 and self.pitch>0 and
                0<self.base<=self.d/2 and self.gap>0 and self.h<2*self.base and
                self.h<self.L and self.pitch/2>self.d and
                self.pitch/2-self.offset-self.h>0 and
                self.pitch*sin(self.angle/2-asin(self.h/self.pitch))>self.d):
            raise ValueError("Outside this model's gate, spacing or thickness assumptions")
    def edges(self):
        # (cell, cell, kind, rail number or band number, sector number)
        for k in range(1,self.rails+1):
            for j in range(self.sectors):
                yield (self.cell(k-1,j),self.cell(k,j),'arc',k,j)
        for k in range(1,self.rails):
            for j in range(self.sectors):
                yield (self.cell(k,j-1),self.cell(k,j),'spoke',k,j)

def geometry(m,cuts):
    """Return round centerline primitives. Clipping below -base only removes material."""
    m.check()
    holes={tuple(e[2:]) for i,e in enumerate(m.edges()) if i in cuts}
    arcs=[]; rods=[]
    for k in range(1,m.rails+1):
        R=k*m.pitch
        angles=[(j+.5)*m.angle for j in range(m.sectors) if ('arc',k,j) in holes]
        a=asin(m.h/R)
        if not angles: arcs.append((R,0.,TAU))
        for p,q in zip(angles,angles[1:]+[angles[0]+TAU] if angles else []):
            arcs.append((R,p+a,q-a))
        if k==m.rails: continue
        for j in range(m.sectors):
            ang=j*m.angle
            if ('spoke',k,j) in holes:
                c=R+m.pitch/2+m.offset
                rods.extend([(ang,R,c-m.h),(ang,c+m.h,R+m.pitch)])
            else: rods.append((ang,R,R+m.pitch))
    return arcs,rods

def path_in_tree(edges,ids,start,end):
    # Adding the n-1 chosen edges must not make any cycle.
    parent=list(range(end+1))
    def root(u):
        while u!=parent[u]: u=parent[u]
        return u
    for i in ids:
        a,b=edges[i][:2]
        u,v=root(a),root(b)
        if u==v: return
        parent[u]=v
    adj=[[] for i in parent]
    for i in ids:
        a,b=edges[i][:2]
        adj[a].append((b,i));adj[b].append((a,i))
    queue=[(start,-1,[start],[])]
    for u,prev,cells,route in queue:
        if u==end: return cells,route
        for v,i in adj[u]:
            if v!=prev: queue.append((v,u,cells+[v],route+[i]))

def rank(m,edges,cells,route):
    bands=[m.band(u) for u in cells]
    dr=[b-a for a,b in zip(bands,bands[1:]) if b!=a]
    rev=sum(x!=y for x,y in zip(dr,dr[1:]))
    kinds=[edges[i][2] for i in route]
    turns=sum(a!=b for a,b in zip(kinds,kinds[1:]))
    # Avoid consecutive gates that are taken in one straight push.
    runs=sum(x==y=='arc' and cells[i+1]!=0 for i,(x,y) in enumerate(zip(kinds,kinds[1:])))
    return (len(route),rev,turns,-runs)

def motions(m,edges,cells,route):
    # The tip chord midpoint is at radius a+offset. The hoop center is at a+L.
    points=[m.pose(m.rails-1,0)]
    def add(r,phi):
        ra,t=points[-1]
        phi=t+(phi-t+pi)%TAU-pi
        if abs(ra-r)+abs(t-phi)>1e-8: points.append((r,phi))
    for u,v,i in zip(cells,cells[1:],route):
        p,q,kind,k,j=edges[i]
        if kind=='arc':
            add(*m.pose(m.band(u),j))
            add(*m.pose(m.band(v),j))
        else:
            add(*m.pose(k,j if v==q else j-1))
    add(points[-1][0]+12,points[-1][1])
    return points

def angle_distance(a,b,c,d):
    """Smallest circular distance between intervals including wraparound."""
    if a>b: a,b=b,a
    if d-c>=TAU-1e-12: return 0.
    return max(0.,abs(((a+b-c-d)*.5+pi)%TAU-pi)-.5*((b-a)+(d-c)))

def closest(lo,hi,u,v,angle):
    """Minimum planar length between two intervals on rays from the origin."""
    c=cos(angle)
    def edge(x,l,h):
        y=min(h,max(l,x*c))
        return hypot(y-x*c,x*sin(angle))
    return min(edge(lo,u,v),edge(hi,u,v),edge(u,lo,hi),edge(v,lo,hi))

def clearance(m,shapes,p,q):
    """Continuous lower bound for one entire radial slide or orbital sweep.
    Distance squared is affine in cos(hoop parameter). Only the two extremes
    are needed. Each is minimized over the two radial intervals analytically.
    """
    a,t=p; b,w=q
    if abs(a-b)>1e-7 and abs(t-w)>1e-7: raise ValueError("mixed leg")
    if min(a,b)<=0: raise ValueError("nonpositive radius")
    lo,hi=sorted([a,b]); arcs,rods=shapes
    obstacles=[(R,R,angle_distance(t,w,l,h)) for R,l,h in arcs]
    obstacles.extend((x,y,angle_distance(t,w,f,f)) for f,x,y in rods)
    best=inf
    for x,y,ang in obstacles:
        for dr,z in ((m.offset,m.h),(2*m.L,0.)):
            best=min(best,hypot(z,closest(lo+dr,hi+dr,x,y,ang)))
    return best-m.d

def solve(m,cuts):
    edges=list(m.edges())
    assert len(cuts)==m.end and len(set(cuts))==len(cuts)
    answer=path_in_tree(edges,cuts,m.periphery,m.end)
    if answer is None: raise ValueError('gate set must be a dual spanning tree')
    cells,route=answer
    points=motions(m,edges,cells,route)
    shapes=geometry(m,cuts)
    margins=[clearance(m,shapes,p,q) for p,q in zip(points,points[1:])]
    return dict(model=vars(m),cuts=list(cuts),openings=[edges[i] for i in cuts],
                score=rank(m,edges,cells,route),cells=cells,gate_order=route,
                poses_mm_deg=[(r,degrees(t)) for r,t in points],
                clearance_mm=margins,min_clearance_mm=min(margins))

def search(m,out,record=True):
    m.check()
    edges=list(m.edges())
    if m.end>=len(edges): raise ValueError
    labels={e[2:]:i for i,e in enumerate(edges)}
    flips=[labels[k,b,(-j-(k=='arc'))%m.sectors] for a,z,k,b,j in edges]
    hist=Counter(); trees=0; raw=0; rows=[]
    for ids in combinations(range(len(edges)),m.end):
        raw+=1
        path=path_in_tree(edges,ids,m.periphery,m.end)
        if not path: continue
        trees+=1
        if tuple(sorted(flips[i] for i in ids))<ids: continue
        cells,route=path
        score=rank(m,edges,cells,route)
        hist[len(route)]+=1
        rows.append((score,ids))
    rows.sort(key=lambda z:(tuple(-x for x in z[0]),z[1]))
    stats=dict(gate_subsets=raw,trees=trees,mirror_reduced=len(rows),min_crossing_histogram=dict(sorted(hist.items())))
    print(json.dumps(stats,indent=2))
    if record:
        with (out/'ranked.csv').open('w',newline='') as f:
            writer=csv.writer(f)
            writer.writerow(['crossings','radial_reversals','switches','negative_straight_pairs','gate_ids'])
            for score,ids in rows: writer.writerow([*score,' '.join(map(str,ids))])
    return rows,stats

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rails',type=int,default=2,choices=[2,3])
    p.add_argument('--sectors',type=int,default=4,choices=[3,4,5])
    p.add_argument('--gap',type=float,default=4.8)
    p.add_argument('--pitch',type=float,default=22)
    p.add_argument('--rank',type=int,default=1)
    p.add_argument('--min-margin',type=float,default=0.8)
    p.add_argument('--out',type=Path,default=Path("run"))
    args=p.parse_args()
    m=Model(args.rails,args.sectors,args.pitch,gap=args.gap)
    folder=args.out;folder.mkdir(exist_ok=True,parents=True)
    rows,stats=search(m,folder)
    if not 1<=args.rank<=len(rows): raise ValueError('rank outside results')
    result=solve(m,rows[args.rank-1][1])
    print(result)
    if result['min_clearance_mm']<args.min_margin: raise ValueError("candidate failed clearance threshold")
    (folder/'design.json').write_text(json.dumps(dict(**result,rank=args.rank,search=stats),indent=2)+'\n')
if __name__=='__main__': main()
