import sys
from collections import Counter
sys.path.insert(0,'.')
from try3 import nb,comps,strong
def dec(m,r,c): return tuple(''.join('o' if m>>(i*c+j)&1 else '#' for j in range(c)) for i in range(r))
def pos(cube):
    xy,xz,yz=cube
    return {(x,y,z) for x in range(len(xy)) for y in range(len(xy[0])) for z in range(len(xz[0])) if xy[x][y]==xz[x][z]==yz[y][z]=='o'}
def cyc(P):
    V=len(P);E=sum(q in P for p in P for q in nb(p))//2;return V,E
def simplify(P):
    # collapse: remove free faces is hard; use pieces graph over x
    X=max(p[0] for p in P)+1
    lay=[comps([p for p in P if p[0]==x]) for x in range(X)]
    idx={};
    for x,l in enumerate(lay):
        for k,c in enumerate(l):
            for p in c: idx[p]=(x,k)
    E=Counter()
    for x in range(X-1):
        inter=[p for p in P if p[0]==x and (x+1,p[1],p[2]) in P]
        for c in comps(inter):
            p=next(iter(c)); E[idx[p],idx[(x+1,p[1],p[2])]]+=1
    return E
def reduce(E):
    # multigraph: prune leaves, suppress degree two
    edges=[]
    for (a,b),m in E.items(): edges+= [(a,b)]*m
    while True:
        deg=Counter()
        for a,b in edges: deg[a]+=1;deg[b]+=1
        leaf=[v for v in deg if deg[v]==1]
        if leaf: edges=[e for e in edges if not(e[0] in leaf or e[1] in leaf)];continue
        two=[v for v in deg if deg[v]==2 and not any(a==b==v for a,b in edges)]
        if not two: break
        v=two[0]; inc=[e for e in edges if v in e]
        if len(inc)==1: break
        ends=[(a if b==v else b) for a,b in inc]
        for e in inc: edges.remove(e)
        edges.append(tuple(ends))
    return edges
T=Counter()
best=None
for l in open('dump344.txt'):
    b1,a,b,d=l.split(); cube=(dec(int(a,16),3,4),dec(int(b,16),3,4),dec(int(d,16),4,4))
    P=pos(cube); e=reduce(simplify(P)); 
    kind=(len({v for x in e for v in x}),len(e),sum(a==b for a,b in e))
    T[kind]+=1
    s=all(strong(f) for f in cube)
    sq=None
    if best is None or (len(P))<best[0]: best=(len(P),cube,s,e)
    print(len(P),cube,'strong',s,kind)
print(T);print(best)
