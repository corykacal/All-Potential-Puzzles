# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import random, sys, itertools, time
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
class Box:
    def __init__(s,room,shapes,falls):
        s.room=frozenset(room); s.sh=[tuple(c) for c in shapes]; s.f=falls; s.n=len(shapes)
        r=range(s.n)
        s.groups=[g for k in range(1,s.n+1) for g in itertools.combinations(r,k)]
        s.pg=[g for g in s.groups if any(not falls[i] for i in g)]
        s.fg=[g for g in s.groups if all(falls[i] for i in g)]
        s.memo={}
    def ok(s,a):
        if a in s.memo: return s.memo[a]
        seen=set(); r=True
        for i in range(s.n):
            p=a[i]
            for c in s.sh[i]:
                q=(c[0]+p[0],c[1]+p[1],c[2]+p[2])
                if q not in s.room or q in seen: r=False; break
                seen.add(q)
            if not r: break
        s.memo[a]=r; return r
    def mv(s,a,g,d): 
        l=list(a)
        for i in g: l[i]=(a[i][0]+d[0],a[i][1]+d[1],a[i][2]+d[2])
        return tuple(l)
    def pushes(s,a,dirs=D):
        for d in dirs:
            for g in s.pg:
                b=s.mv(a,g,d)
                if s.ok(b): yield d,g,b
    def drops(s,a,single=False):
        for g in s.fg:
            if single and len(g)>1: continue
            b=s.mv(a,g,(0,0,-1))
            if s.ok(b): yield b
    def ends(s,a,single=False):
        seen={a}; st=[a]; out=set()
        while st:
            x=st.pop(); k=0
            for b in s.drops(x,single):
                k+=1
                if b not in seen: seen.add(b); st.append(b)
            if k==0: out.add(x)
        return out
def poly(rng,k):
    c=[(0,0,0)]
    while len(c)<k:
        q=rng.choice(c); d=rng.choice(D); q=(q[0]+d[0],q[1]+d[1],q[2]+d[2])
        if q not in c: c.append(q)
    return c
def rnd(rng,dims,n,kmax,drop=0.0):
    X,Y,Z=dims
    room=[(x,y,z) for x in range(X) for y in range(Y) for z in range(Z) if rng.random()>=drop]
    R=set(room)
    for _ in range(60):
        used=set(); sh=[]; 
        for i in range(n):
            for _ in range(40):
                p=poly(rng,rng.randint(1,kmax)); o=rng.choice(room) if room else (0,0,0)
                q=[(c[0]+o[0],c[1]+o[1],c[2]+o[2]) for c in p]
                if all(c in R and c not in used for c in q): used|=set(q); sh.append(q); break
            else: break
        if len(sh)==n:
            f=[True]*n
            h=rng.sample(range(n),rng.randint(1,max(1,n-1)))
            for i in h: f[i]=False
            return Box(room,sh,f)
    return None
