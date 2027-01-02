# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools, sys, time
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def add(a,b): return (a[0]+b[0],a[1]+b[1],a[2]+b[2])
def conn(C):
    C=set(C); s=[next(iter(C))]; seen=set(s)
    while s:
        a=s.pop()
        for d in D:
            b=add(a,d)
            if b in C and b not in seen: seen.add(b); s.append(b)
    return len(seen)==len(C)
# ---- box with weight
def hollow(N,x,y,z):
    return ((z==2 and 0<=x<=3*N-2 and 0<=y<=2*N-2 and (x%3==0 or (x%3==1 and y%2==0)))
     or (z==1 and -2<=x<=3*N-1 and -1<=y<=2*N-1)
     or (z==0 and 0<=x<=3*N-2 and 0<=y<=2*N-2 and y%2==0)
     or (z==-1 and 0<=x<=3*N-3 and 2*x==3*y)
     or (-4<=z<=-2 and 0<=x<=3*N-3 and 0<=y<=2*N-2)
     or (-4<=z<=-2 and -2<=x<=-1 and y==0))
def box(N): return {(x,y,z) for x in range(-2,3*N+1) for y in range(-2,2*N+1) for z in range(-5,4) if not hollow(N,x,y,z)}
def door(N): return {(-3,y,1) for y in range(-2,2*N+1)}
def hole(N,T,x,y): return 0<=x<=3*N-2 and 0<=y<=2*N-2 and ((x%3==1 and y%2==0 and (x//3,y//2) in T) or 2*x==3*y)
def card(N,T): return {(x,y,1) for x in range(-2,3*N) for y in range(-1,2*N) if not hole(N,T,x,y)}
def lift(N):
    return ({(x,y,-4) for x in range(0,3*N-2) for y in range(0,2*N-1)}|{(3*j,2*j,z) for j in range(N) for z in range(-4,0)}|{(x,0,-4) for x in (-3,-2,-1)})
def sh(C,d): return {add(c,d) for c in C}
# ---- simple box
def hollow1(N,x,y,z):
    return ((z==2 and 0<=x<=2*N-2 and 0<=y<=2*N-2 and x%2==0) or (z==1 and -2<=x<=2*N-1 and -1<=y<=2*N-1)
     or (z==0 and 0<=x<=2*N-2 and 0<=y<=2*N-2 and y%2==0))
def box1(N): return {(x,y,z) for x in range(-2,2*N+1) for y in range(-2,2*N+1) for z in range(-1,4) if not hollow1(N,x,y,z)}
def card1(N,T): return {(x,y,1) for x in range(-2,2*N) for y in range(-1,2*N) if not (0<=x<=2*N-2 and 0<=y<=2*N-2 and x%2==0 and y%2==0 and ((x//2,y//2) in T or x==y))}
def reach(adj,a):
    s=[a]; seen={a}
    while s:
        u=s.pop()
        for v in adj.get(u,()):
            if v not in seen: seen.add(v); s.append(v)
    return seen
def judge(states,steps,lane,N,want,name):
    """steps: set of (a,b). inside a lane strongly connected, changes exactly = want"""
    got={(lane(a),lane(b)) for a,b in steps if lane(a)!=lane(b)}
    assert got==want,(name,got,want)
    for i in range(N):
        S=[s for s in states if lane(s)==i]; f={};g={}
        for a,b in steps:
            if lane(a)==lane(b)==i: f.setdefault(a,[]).append(b); g.setdefault(b,[]).append(a)
        if not(S and reach(f,S[0])==set(S)==reach(g,S[0])): print(name,'not connected',i,want,S[:3],sorted(set(S)-reach(f,S[0]))[:6],sorted(set(S)-reach(g,S[0]))[:6]); raise SystemExit
def tables(N,diag):
    P=[(i,j) for i in range(N) for j in range(N) if diag or i!=j]
    for m in range(1<<len(P)): yield {P[t] for t in range(len(P)) if m>>t&1}
t0=time.time()
for N in range(1,5):
    B=box(N);Dr=door(N);L=lift(N);full={(i,j) for i in range(N) for j in range(N)};F=card(N,full);S=B|Dr
    assert conn(B) and conn(L) and conn(card(N,full)) and not(B&Dr)
    assert not(S&F)
    # lift and card: every group move that is possible in the most open card
    for h in range(3):
        assert not(sh(L,(0,0,h))&(S|card(N,set())))
        for d in D:
            for lm,cm in ((1,0),(0,1),(1,1)):
                l=sh(L,add((0,0,h),d if lm else (0,0,0))); c=sh(F,d if cm else (0,0,0))
                ok=not(l&S) and not(c&S) and not(l&c)
                assert ok==(lm==1 and cm==0 and d[:2]==(0,0) and 0<=h+d[2]<=2),(N,h,d,lm,cm,ok)
    cnt=0
    Ls=[sh(L,(0,0,h)) for h in range(3)]
    for T in tables(N,N<4):
        C=card(N,T); cnt+=1
        def free(p,h): return p not in B and p not in C and p not in Ls[h]
        def lane(s): return s[0][1]//2 if s[0][2]<=0 else s[0][0]//3
        # all arrangements reached without weight
        q=[((3*i,2*i,2),2) for i in range(N)]; seen=set(q); slides=set()
        while q:
            a=q.pop(); p,h=a; out=[(add(p,d),h) for d in D]
            for e in (1,-1):
                if 0<=h+e<=2: out+=[(p,h+e),(add(p,(0,0,e)),h+e)]
            for b in out:
                if free(*b):
                    slides.add((a,b))
                    if b not in seen: seen.add(b); q.append(b)
        assert all(-1<=p[0]<=3*N and 0<=p[2]<=2 for p,h in seen)
        sym={(i,j) for i in range(N) for j in range(N) if i!=j and ((i,j) in T or (j,i) in T)}
        judge(seen,slides,lane,N,sym,'no weight, big box')
        # weight
        rest={(p,h) for p,h in seen if not free(add(p,(0,0,-1)),h)}
        turns=set(); falls=set()
        for a,b in slides:
            if a in rest and (a[0][2]==b[0][2] or a[1]!=b[1]):
                p,h=b
                while free(add(p,(0,0,-1)),h): p=add(p,(0,0,-1))
                turns.add((a,(p,h)))
                if a[0][2]>=1 and p[2]==0 and p[0]%3==1: falls.add((lane(a),lane((p,h))))
        assert all(b in rest for a,b in turns)
        judge(rest,turns,lane,N,{t for t in T if t[0]!=t[1]},'weight')
        assert falls==T,('falls',falls,T)
    for T in tables(N,False):
        B1=box1(N);C=card1(N,T);assert conn(B1) and conn(C) and not (B1&C)
        q=[(2*i,2*i,2) for i in range(N)];seen=set(q);sl=set()
        while q:
            p=q.pop()
            for d in D:
                b=add(p,d)
                if b not in B1 and b not in C:
                    assert -1<=b[0]<=2*N
                    sl.add((p,b))
                    if b not in seen: seen.add(b);q.append(b)
        sym={(i,j) for i in range(N) for j in range(N) if i!=j and ((i,j) in T or (j,i) in T)}
        judge(seen,sl,lambda p:p[1]//2 if p[2]<=0 else p[0]//2,N,sym,'simple box')
    print(N,'ok',cnt,'tables',round(time.time()-t0,1),'s',flush=True)
