import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import explore, careless
import itertools, functools
N=120; C=5; U=N//C; W=6           # cells of 3 degrees, five lanes, a tooth with its gap is 18 degrees wide
KIND={0:(0,1,0,1),1:(1,0,1,0)}    # teeth of a claw, cell by cell from the bottom
def mask(s,l,pins=()):
    r=0
    for i in range(C):
        lo=i*U-W//2; 
        if (lo-s)%N<l or (s-lo)%N<W: r|=1<<i
    for j,pp in enumerate(pins):
        if (pp-s)%N<l: r|=1<<(C+j)
    return r
@functools.lru_cache(None)
def ring(lens,wall=None,g=2):
    """Classes of placements of the pieces of one belt: which lanes each piece covers. Returns {class: {(piece,dir): [(lane bits crossed, next class), ...]}}"""
    m=len(lens); pins=() if wall is None else (wall,)
    M=[[mask(s,l,pins) for s in range(N)] for l in lens]; ad={}
    def free(s,i,t): return all((s[j]-t)%N>=lens[i] and (N-(s[j]-t)%N)%N>=lens[j] and s[j]!=t for j in range(m) if j!=i)
    for s in itertools.product(range(0,N,g),repeat=m):
        if not all(free(s,i,s[i]) for i in range(m)): continue
        if m==3 and (s[2]-s[0])%N<(s[1]-s[0])%N: continue
        c=tuple(M[i][s[i]] for i in range(m))
        if wall is not None and any(x>>C for x in c): continue
        e=ad.setdefault(c,{})
        for i in range(m):
            for d in (-g,g):
                t=(s[i]+d)%N
                if M[i][t]!=c[i] and not M[i][t]>>C and free(s,i,t): e[(i,d)]=(M[i][t]^c[i],c[:i]+(M[i][t],)+c[i+1:])
    return ad
class Board:
    def __init__(s,kinds,A,B,wall=None,P=2):
        s.k=kinds; s.R=[ring(tuple(A),wall[1] if wall and wall[0]==0 else None) if A else {():{}},ring(tuple(B),wall[1] if wall and wall[0]==1 else None) if B else {():{}}]; s.P=P
    def solid(s,r,p): return sum(1<<i for i in range(C) if KIND[s.k[i]][r+p[i]])
    def moves(s,st):
        p,cs=st; cov=[functools.reduce(int.__or__,c,0) for c in cs]; out=[]
        for i in range(C):
            for d in (-1,1):
                q=p[i]+d
                while 0<=q<=s.P and not any(cov[r]>>i&1 and KIND[s.k[i]][r+q] for r in (0,1)):
                    np=p[:i]+(q,)+p[i+1:]; out.append((("claw",i,q),(np,cs))); q+=d
        for r in (0,1):
            sol=s.solid(r,p)
            for key in s.R[r][cs[r]]:
                c=cs[r]; seen=0
                while key in s.R[r][c] and seen<20:
                    b,n=s.R[r][c][key]
                    if b&sol: break
                    c=n; seen+=1
                    if c==cs[r]: break
                    out.append((("AB"[r],key[0],key[1],c[key[0]]),(p,(c,cs[1]) if r==0 else (cs[0],c))))
        return out
    def goals(s):
        p=(s.P,)*C; a,b=s.solid(0,p),s.solid(1,p)
        return [(p,(x,y)) for x in s.R[0] for y in s.R[1] if not any(c&a for c in x) and not any(c&b for c in y)]
    def hardest(s):
        from collections import deque
        g=s.goals(); dist={x:0 for x in g}; q=deque(g); best=None
        while q:
            x=q.popleft()
            if not any(x[0]): best=x
            for _,y in s.moves(x):
                if y not in dist: dist[y]=dist[x]+1; q.append(y)
        return best,(dist[best] if best else None),dist
def decisions(b,st,dist):
    """Along one shortest solution: steps where some other sensible move (not undoing, different piece) leads away."""
    path=[st]; 
    while dist[path[-1]]: path.append(min((y for _,y in b.moves(path[-1])),key=lambda y:dist[y]))
    d=0;opts=[]
    for a,x in zip([None]+path,path[:-1]):
        good=[y for _,y in b.moves(x) if dist[y]<dist[x]]; bad=[y for _,y in b.moves(x) if dist[y]>=dist[x] and y!=a and not (a and y in {z for _,z in b.moves(a)})]
        opts.append((len(good),len(bad))); d+=bool(bad)
    return d,opts
if __name__=="__main__":
    import re,glob
    rows=set()
    for f in glob.glob("alt_5_2_6_*.txt"):
        for l in open(f):
            m=re.match(r"(\d+) states (\d+) goals (\d+) bits (.*?) arcs \[(.*?) \] \[(.*?) \]",l)
            if m: rows.add((int(m[1]),int(m[2]),int(m[3]),tuple(0 if x=="0101" else 1 for x in m[4].split()),tuple(map(int,m[5].split())),tuple(map(int,m[6].split()))))
    seen={}
    for r in sorted(rows,reverse=True): seen.setdefault((r[0],r[1],r[2],r[3],len(r[4]),len(r[5])),[]).append(r)
    print(len(seen))
    for k,v in list(seen.items())[:45]:
        r=v[len(v)//2]; b=Board(r[3],r[4],r[5]); st,n,dist=b.hardest()
        G=lambda s:all(x==2 for x in s[0])
        loops=0
        for rr in (0,1):
            for j in range(C):
                w=Board(r[3],r[4],r[5],wall=(rr,j*U+U//2))
                if st[1][rr] in w.R[rr]:
                    e=explore(st,w.moves,G); loops+= (e["shortest"] is None); 
                else: loops+=1
        print(n,"states",len(dist),r[3:],"decisions",decisions(b,st,dist)[0],"careless",careless(st,b.moves,G,tries=60),"walls that kill it",loops,"/10 same",len(v),flush=True)
