import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless
import itertools, functools
N=240; C=5; U=N//C; W=12         # cells of 1.5 degrees, five lanes, a tooth with its gap is 18 degrees wide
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

NAME=["front","2nd","3rd","4th","5th"]
def lanes(m): return "".join(str(i+1) for i in range(C) if m>>i&1) or "-"
def say(mv):
    if mv[0]=="claw": return "claw %d to %s"%(mv[1]+1,["shut","half","open"][mv[2]])
    return "belt %s piece %d %s until it covers %s"%(mv[0],mv[1]+1,"left" if mv[2]>0 else "right",lanes(mv[3]))
KINDS=(0,0,0,1,1); A=(154,); B=(44,24)     # lengths in steps of 1.5 degrees: 231, 66 and 36 degrees; drawn slightly shorter
won=lambda s:all(x==2 for x in s[0])
def report(k=KINDS,a=A,b=B,quiet=False):
    bd=Board(k,a,b); st,n,dist=bd.hardest()
    r=explore(st,bd.moves,won)
    if quiet: return n
    print("shortest",r["shortest"],"positions",r["states"],"choices per position",r["branching"],"dead",r["dead"],"ways of shortest length",r["shortest_solutions"],"winning positions",r["goals"])
    d,o=decisions(bd,st,dist); print("steps of the solution with a tempting wrong choice:",d,"of",n,o)
    print("random play, middle value:",careless(st,bd.moves,won,tries=200))
    # lazy play: open claws whenever possible, never shut one
    import random
    res=[]
    for t in range(200):
        rnd=random.Random(t); s=st
        for j in range(3000):
            if won(s): break
            o=bd.moves(s); g=[y for m,y in o if m[0]=="claw" and sum(y[0])>sum(s[0])] or [y for m,y in o if m[0]!="claw"]
            if not g: break
            s=rnd.choice(g)
        res.append(won(s))
    print("players who only ever open claws and never shut one: %d of 200 win"%sum(res))
    print("START claws",st[0],"belt A covers",[lanes(c) for c in st[1][0]],"belt B covers",[lanes(c) for c in st[1][1]])
    for m in r["route"]: print("  ",say(m))
    for x,(aa,bb) in {}.items():
        if aa and bb:
            q=Board(k,aa,bb); s=(st[0],(st[1][0][1:] if x[:2]=="A1" else st[1][0][:1],st[1][1]))
        else: q=Board(k,aa,()); s=(st[0],(st[1][0],()))
        print(x,"->",explore(s,q.moves,won)["shortest"])
    for rr in (0,1):
        out=[]
        for j in range(C):
            w=Board(k,a,b,wall=(rr,j*U+U//2))
            out.append("covered" if st[1][rr] not in w.R[rr] else explore(st,w.moves,won)["shortest"])
        print("belt","AB"[rr],"cut open by a wall between two claws:",out)
    for c in range(C):
        q=Board(k,a,b); s0=st
        mv=lambda s,c=c:[(m,y) for m,y in q.moves(s) if not(m[0]=="claw" and m[1]==c)]
        g=lambda s,c=c:all(x==2 for i,x in enumerate(s[0]) if i!=c)
        print("claw",c+1,"left alone ->",explore(s0,mv,g)["shortest"])
    return st
if __name__=="__main__": report()
