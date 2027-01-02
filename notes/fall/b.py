# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,sys.argv[1]); from t import *
rng=random.Random(1); t0=time.time(); V=[(0,0,1),(0,0,-1)]
boxes=turns=0; bad=0; sbad=[]; moved=0; multi=0
while time.time()-t0<40:
    B=rnd(rng,(rng.choice([1,2,3]),rng.choice([1,2,3]),rng.choice([3,4,5])),rng.choice([2,3,4]),6,rng.choice([0,0.1,0.25]))
    if not B: continue
    s=(((0,0,0),)*B.n); boxes+=1
    # vertical component of s, all rests, with group falls
    seen={s}; st=[s]; 
    while st:
        x=st.pop()
        for _,_,b in B.pushes(x,V):
            if b not in seen: seen.add(b); st.append(b)
        for b in B.drops(x):
            if b not in seen: seen.add(b); st.append(b)
    hand=[i for i in range(B.n) if not B.f[i]]
    rest={}
    for x in seen:
        if not any(True for _ in B.drops(x)):
            k=tuple(x[i] for i in hand); rest.setdefault(k,set()).add(x)
    for k,v in rest.items():
        if len(v)>1: bad+=1; print("two rests",B.room,B.sh,B.f,v)
    for v in rest.values():
        for x in v:
            T={}
            for d,g,b in B.pushes(x,V):
                e=B.ends(b)
                if len(e)!=1: bad+=1; print("ends",e)
                T[next(iter(e))]=d
            for c,d in T.items():
                turns+=1; moved+= c!=x
                diff=[(c[i][2]-x[i][2]) for i in range(B.n)]
                if not (all(q in(0,d[2]) for q in diff)): bad+=1; print("not slide")
                if x not in {next(iter(B.ends(b))) for _,_,b in B.pushes(c,V)}: bad+=1; print("no undo",B.room,B.sh,B.f,x,c)
    # single falls: does one direction get a memory?
    if len(sbad)<400 and not any(True for _ in B.drops(s,True)):
        sz=sum(map(len,B.sh))
        k0=tuple(s[i] for i in hand); se={s}; st=[s]; par={s:None}
        while st:
            x=st.pop()
            for _,_,b in B.pushes(x,V):
                for c in B.ends(b,True):
                    if c not in se: se.add(c); st.append(c); par[c]=x
        for c in se:
            if c!=s and tuple(c[i] for i in hand)==k0: sbad.append((sz,B.n,sorted(B.room),B.sh,B.f,c)); break
print("boxes",boxes,"turns",turns,"moved",moved,"bad",bad,"single-fall memory cases",len(sbad))
sbad.sort(key=lambda r:(r[0],r[1],len(r[2])))
for r in sbad[:2]: print(r)
