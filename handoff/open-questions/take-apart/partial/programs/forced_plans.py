"""Solids for 'one free axis for each pair'. Checks by brute-force play."""
import sys, random
from itertools import combinations
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..', '..', 'lab', 'apart'))
from first_moves import owners, connected, shifted

def box(x0,x1,y0,y1,z0,z1):
    return {(x,y,z) for x in range(min(x0,x1),max(x0,x1)+1) for y in range(min(y0,y1),max(y0,y1)+1) for z in range(min(z0,z1),max(z0,z1)+1)}

def plan(n, colour, L):
    """colour(p,q) in 0 (x) or 1 (y) for p<q. Post of p at (G p, -G p)."""
    G=4; H=6
    far=G*(n-1)+3
    parts=[set() for _ in range(n)]
    pairs=list(combinations(range(n),2))
    for p in range(n): parts[p]|=box(G*p,G*p,-G*p,-G*p,0,H*len(pairs))
    for k,(p,q) in enumerate(pairs):
        z=H*k+3
        if colour(p,q)==0:
            # p arm at y=-4p along x; sleeve around the rod of q. rod at (far.., -4p, z)
            yp,yq=-G*p,-G*q
            # p: arm at level z-2, then the tray z-1..z+1 round the rod
            parts[p]|=box(G*p,far+L-1,yp,yp,z-2,z-2)
            tube=box(far,far+L-1,yp-1,yp+1,z-1,z+1)-box(far,far+L-1,yp,yp,z,z)
            parts[p]|=tube|box(far,far+L-1,yp,yp,z-2,z-1)
            # q: arm at level z-? must pass p's arm: q arm at y=-4q at level z, to x=far+L+1, then y up
            parts[q]|=box(G*q,far+L+1,yq,yq,z,z)|box(far+L+1,far+L+1,yq,yp,z,z)|box(far,far+L+1,yp,yp,z,z)
        else:
            # mirror: swap roles. (x,y) -> (-y,-x) maps post p to itself, p front in y.
            # q has the sleeve at x=4q, p has the rod, p arm at x=4p going +y
            xp,xq=G*p,G*q
            fy=3
            parts[q]|=box(xq,xq,-G*q,fy+L-1,z-2,z-2)
            tube=box(xq-1,xq+1,fy,fy+L-1,z-1,z+1)-box(xq,xq,fy,fy+L-1,z,z)
            parts[q]|=tube|box(xq,xq,fy,fy+L-1,z-2,z-1)
            parts[p]|=box(xp,xp,-G*p,fy+L+1,z,z)|box(xp,xq,fy+L+1,fy+L+1,z,z)|box(xq,xq,fy,fy+L+1,z,z)
    return parts

def legal(parts,pos):
    seen=set()
    for s,(a,b,c) in zip(parts,pos):
        for (x,y,z) in s:
            t=(x+a,y+b,z+c)
            if t in seen: return False
            seen.add(t)
    return True

def reach(parts,present,L):
    """relative arrangements reachable while nobody moved L from the others; returns set"""
    ps=[parts[i] for i in present]; n=len(ps)
    def norm(pos):
        b=pos[0]; return tuple((x-b[0],y-b[1],z-b[2]) for x,y,z in pos)
    start=norm([(0,0,0)]*n); seen={start}; todo=[start]; exits=set()
    while todo:
        s=todo.pop()
        for m in range(1,2**n-1):
            for a in range(3):
                t=norm([shifted(c,a) if m>>i&1 else c for i,c in enumerate(s)])
                if t in seen or not legal(ps,t): continue
                seen.add(t)
                spread=max(abs(u[k]-v[k]) for u in t for v in t for k in range(3))
                if spread>=L: exits.add(t); continue
                todo.append(t)
    return seen,exits

if __name__=="__main__":
    L=5
    for n in (2,3,4):
        prs=list(combinations(range(n),2))
        for bits in range(2**len(prs)):
            col={e:bits>>i&1 for i,e in enumerate(prs)}
            parts=plan(n,lambda p,q:col[p,q],L)
            assert owners(parts) is not None,(n,col)
            assert all(connected(p) for p in parts)
            seen,ex=reach(parts,range(n),L)
            if n<4 or bits%7==0: print(n,col,len(seen),sorted(ex))
