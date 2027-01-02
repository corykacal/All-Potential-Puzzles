"""Three-axis cube machine (x,y,z) with pairwise mazes, from a 4-page book drawing of a graph.
spine point p sits at x=2p. page 1: y>=2,z=0; page 2: y<=-2,z=0; page 3: z>=2,y=0; page 4: z<=-2,y=0."""
import itertools,random,sys
from collections import deque,defaultdict
GATE={(0,-1),(1,-1),(1,0),(1,1),(0,1),(-1,1),(-1,0)}
def mazes(npts,arcs):
    """arcs: list of (a,b,page) a<b spine points. returns Rxy,Rxz as sets, Ryz"""
    X=range(0,2*npts-1)
    M={1:set(),2:set(),3:set(),4:set()}
    for pg in (1,2,3,4):
        A=sorted([(b-a,a,b) for a,b,q in arcs if q==pg])
        # depth = nesting height; each arc uses own pair of legs; several arcs may share a spine point => bus through shared leg
        lev={}
        for w,a,b in A:
            h=3
            for (c,d),k in lev.items():
                if a<=c and d<=b: h=max(h,k+2)
                elif c<=a and b<=d: raise ValueError
                elif not(d<=a or b<=c): raise ValueError(('cross',(a,b),(c,d),pg))
            lev[(a,b)]=h
        for (a,b),h in lev.items():
            for t in range(1,h+1): M[pg]|={(2*a,t),(2*b,t)}
            for x in range(2*a,2*b+1): M[pg].add((x,h))
    Rxy={(x,0) for x in X}|{(2*p,s) for p in range(npts) for s in(-1,1)}|{(x,t) for x,t in M[1]}|{(x,-t) for x,t in M[2]}
    Rxz={(x,0) for x in X}|{(2*p,s) for p in range(npts) for s in(-1,1)}|{(x,t) for x,t in M[3]}|{(x,-t) for x,t in M[4]}
    Y=max(abs(y) for _,y in Rxy);Z=max(abs(z) for _,z in Rxz)
    Ryz=set(GATE)|{(y,0) for y in range(2,Y+1)}|{(-y,0) for y in range(2,Y+1)}|{(0,z) for z in range(2,Z+1)}|{(0,-z) for z in range(2,Z+1)}
    return Rxy,Rxz,Ryz
def space(Rxy,Rxz,Ryz):
    byx=defaultdict(list)
    for x,y in Rxy: byx[x].append(y)
    zx=defaultdict(list)
    for x,z in Rxz: zx[x].append(z)
    return {(x,y,z) for x in byx for y in byx[x] for z in zx[x] if (y,z) in Ryz}
def nb(p,T):
    for i in range(3):
        for d in(-1,1):
            q=p[:i]+(p[i]+d,)+p[i+1:]
            if q in T: yield q
def quotient(T,npts):
    """remove junction cells, label; return multigraph on spine points, number of comps, euler char"""
    J={(y,z) for y,z in GATE}
    junction=lambda p:(p[1],p[2]) in J
    st={p for p in T if junction(p)}
    assert all(p[0]%2==0 for p in st),'x moves inside a junction'
    edges=[];seen=set()
    for s in T-st:
        if s in seen: continue
        comp={s};q=[s];ends=set()
        while q:
            a=q.pop()
            for b in nb(a,T):
                if b in st: ends.add((b[0]//2,a))
                elif b not in comp: comp.add(b);q.append(b)
        seen|=comp;edges.append(sorted({e for e,_ in ends}))
    V=len(T);E=sum(1 for p in T for i in range(3) if p[:i]+(p[i]+1,)+p[i+1:] in T)
    F=sum(1 for p in T for i,j in((0,1),(0,2),(1,2)) if all(tuple(p[k]+(a if k==i else b if k==j else 0) for k in range(3)) in T for a in(0,1) for b in(0,1)))
    C=sum(1 for p in T if all((p[0]+a,p[1]+b,p[2]+c) in T for a in(0,1) for b in(0,1) for c in(0,1)))
    # components
    left=set(T);k=0
    while left:
        k+=1;q=[left.pop()]
        while q:
            for b in list(nb(q.pop(),left)): left.discard(b);q.append(b)
    return edges,k,V-E+F-C,F
def pages(n,E,order=None,tries=2000,rng=random.Random(1)):
    """try to put edges in 4 pages with vertices at spine points in a good order"""
    for _ in range(tries):
        o=list(range(n));rng.shuffle(o);pos={v:i for i,v in enumerate(o)}
        A=[tuple(sorted((pos[a],pos[b]))) for a,b in E];rng.shuffle(A);out=[];pg={1:[],2:[],3:[],4:[]}
        for a,b in A:
            for p in (1,2,3,4):
                if all(not(a<c<b<d or c<a<d<b) for c,d in pg[p]): pg[p].append((a,b));out.append((a,b,p));break
            else: break
        else: return pos,out
if __name__=='__main__':
    tests={'K5':(5,list(itertools.combinations(range(5),2))),'K33':(6,[(a,b) for a in range(3) for b in range(3,6)]),
     'Petersen':(10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]),
     'K7':(7,list(itertools.combinations(range(7),2)))}
    for name,(n,E) in tests.items():
        pos,A=pages(n,E); R=mazes(n,A); T=space(*R); ed,k,chi,F=quotient(T,n)
        want=sorted(sorted((a,b)) for a,b,_ in A)
        print(name,'poses',len(T),'comps',k,'chi',chi,'graph chi',n-len(E),'squares',F,'arcs match',sorted(ed)==want, 'size',[len(r) for r in R], 'travel',2*n-1,max(y for _,y in R[0]),max(y for _,y in R[1]))
        if sorted(ed)!=want: print(sorted(ed),want)
