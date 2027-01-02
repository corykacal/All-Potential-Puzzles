# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,sys.argv[1]); from t import *
# explicit single-fall example: C of five cubes, a cube in its mouth, a hand cube below
C=[(0,0,1),(1,0,1),(0,0,2),(0,0,3),(1,0,3)]; M=[(1,0,2)]; H=[(0,0,0)]
room=[(x,0,z) for x in (0,1) for z in range(0,5)]
B=Box(room,[H,C,M],[False,True,True]); s=((0,0,0),)*3
print("single example: rest1",not list(B.drops(s,True)),"rest",not list(B.drops(s)))
up=B.mv(s,(0,1,2),(0,0,1)); dn=B.mv(up,(0,),(0,0,-1)); print(B.ok(up),B.ok(dn),B.ends(up,True)=={up},B.ends(dn,True)=={dn},B.ends(dn)=={s})
rng=random.Random(2); t0=time.time(); n=bad=turns=irr=side=rel=0; loops=0; best=None
while time.time()-t0<45:
    B=rnd(rng,(rng.choice([1,2,3]),rng.choice([1,2]),rng.choice([2,3,4])),rng.choice([2,3]),4,rng.choice([0,0.15,0.3]))
    if not B: continue
    n+=1; s=((0,0,0),)*B.n
    # height law on a random walk, closed plays
    x=s; f=r=0; fl=[i for i in range(B.n) if B.f[i]]; hist={s:(0,0)}
    for _ in range(60):
        o=[(b,None) for _,_,b in B.pushes(x)]+[(b,1) for b in B.drops(x)]
        if not o: break
        y,_=rng.choice(o)
        for i in fl:
            d=y[i][2]-x[i][2]; f+=max(0,-d); r+=max(0,d)
            if d>0 and not any(y[j][2]==x[j][2]+1 for j in range(B.n) if not B.f[j]): bad+=1; print("rise without hand lift")
        h=lambda a:sum(a[i][2] for i in fl)
        if h(y)+f!=h(s)+r: bad+=1; print("law")
        if y in hist:
            loops+=1
            if f-hist[y][0]!=r-hist[y][1]: bad+=1; print("loop")
        hist[y]=(f,r); x=y
    # turns from rest
    st=[next(iter(B.ends(s)))]; seen=set(st); T={}
    while st and len(seen)<400:
        x=st.pop(); T[x]={}
        for d,g,b in B.pushes(x):
            e=B.ends(b)
            if len(e)!=1: bad+=1; print("ends")
            c=next(iter(e)); T[x].setdefault(c,[]).append((d,b))
            if c not in seen: seen.add(c); st.append(c)
    if len(seen)>=400: continue
    for x in T:
        for c,l in T[x].items():
            if c==x: continue
            turns+=1
            if x not in T[c]:
                irr+=1
                for d,b in l:
                    if d[2]!=0: bad+=1; print("vertical push not undone")
                    if not any(c[i][2]<x[i][2] for i in fl) : bad+=1; print("no part lower")
                    if b==c: bad+=1
print("boxes",n,"turns",turns,"irreversible",irr,"closed walks",loops,"bad",bad)
