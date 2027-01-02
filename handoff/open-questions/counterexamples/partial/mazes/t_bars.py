import random,sys,itertools,time
from collections import deque
from core import *
R=random.Random(int(sys.argv[1]));T=time.time();lim=float(sys.argv[2])
st=dict(machines=0,sliders=0,multi=0,empty=0,disc=0,hom=0,steps=0,one=0,h2=0,corner=0,tors=0)
def face(h,w,p): return {(a,b) for a in range(h) for b in range(w) if R.random()<p}
def dist(P,src,vis):   # 0-1 search: cost one for visible moves, zero for sliders
    N=len(next(iter(P)));D={s:0 for s in src};dq=deque(src)
    while dq:
        p=dq.popleft()
        for i in range(N):
            for e in(-1,1):
                q=p[:i]+(p[i]+e,)+p[i+1:]
                if q in P:
                    d=D[p]+(i<vis)
                    if q not in D or d<D[q]:
                        D[q]=d;(dq.append if i<vis else dq.appendleft)(q)
    out={}
    for p,d in D.items(): out[p[:vis]]=min(d,out.get(p[:vis],9**9))
    return out
def groups_ok(N,holey,k):
    # k disjoint groups, each a holey pair or >=3 bars
    best=0
    def go(i,free,t):
        nonlocal best
        best=max(best,t+len(free)//3)
        for j in range(i,len(holey)):
            a,b=holey[j]
            if a in free and b in free: go(j+1,free-{a,b},t+1)
    go(0,frozenset(range(N)),0); return best>=k
while time.time()-T<lim:
    N=R.randint(2,5); sizes=[R.choice([1,2,3,3,4]) if N<5 else R.choice([1,2,3,3]) for _ in range(N)]
    den=R.choice([.5,.7,.85,.93]); faces={}
    for i,j in itertools.combinations(range(N),2):
        if R.random()<.75: faces[i,j]=face(sizes[i],sizes[j],den)
        if R.random()<.2 and sizes[i]>=3 and sizes[j]>=3:
            faces[i,j]={(a,b) for a in range(sizes[i]) for b in range(sizes[j])}-{(1,1)}
    P=legal(sizes,faces)
    if len(P)>400: continue
    st['machines']+=1; st['empty']+=not P; st['one']+=1 in sizes
    b=betti(P); 
    if R.random()<.2:
        b3=betti(P,3); st['tors']+= b3!=b
    st['disc']+=b[0]>1
    holey=[e for e,f in faces.items() if loose(f,sizes[e[0]],sizes[e[1]],True)]
    for e,f in faces.items():
        bf=betti(f); assert (len(bf)>1 and bf[1]>0)==(e in holey),(f,)   # hole iff a closed cell misses the rim even through corners
        st['corner']+= (e not in holey) and bool(loose(f,sizes[e[0]],sizes[e[1]]))
    k=len(b)-1; st['h2']+=k>=2
    if k: assert groups_ok(N,holey,k),(sizes,faces,b)
    if N==4 and k>=2:
        B=lambda i,j:(betti(faces[i,j])+[0,0])[1] if (i,j) in faces else 0
        assert b[2]<=B(0,1)*B(2,3)+B(0,2)*B(1,3)+B(0,3)*B(1,2)
    # sliders: cover some closed cells by product sets, any faces, overlaps allowed
    newf={e:set(f) for e,f in faces.items()};sl=[]
    for _ in range(R.randint(1,3)):
        c=[(e,a,q) for e,f in faces.items() for a in range(sizes[e[0]]) for q in range(sizes[e[1]]) if (a,q) not in f]
        if not c: break
        e,a,q=R.choice(c);A={a};Bs={q}
        for v in R.sample(range(sizes[e[0]]),sizes[e[0]]):
            if all((v,z) not in faces[e] for z in Bs) and R.random()<.7:A.add(v)
        for v in R.sample(range(sizes[e[1]]),sizes[e[1]]):
            if all((z,v) not in faces[e] for z in A) and R.random()<.7:Bs.add(v)
        sl.append((e,A,Bs)); newf[e]|={(x,y) for x in A for y in Bs}
    if not sl: continue
    st['sliders']+=len(sl); st['multi']+=len(sl)>1
    n2=sizes+[2]*len(sl)
    for t,((i,j),A,Bs) in enumerate(sl):
        w=N+t
        newf[i,w]={(x,s) for x in range(sizes[i]) for s in(0,1) if s or x not in A}
        newf[j,w]={(x,s) for x in range(sizes[j]) for s in(0,1) if not s or x not in Bs}
        assert not loose(newf[i,w],sizes[i],2) and not loose(newf[j,w],sizes[j],2)
    P2=legal(n2,newf)
    assert {p[:N] for p in P2}==P
    if not P: continue
    if len(P2)<1500:
        assert betti(P2)==b,(sizes,faces,sl); st['hom']+=1
    # every visible step from every setting, each slider moved at most once
    for p in P2:
        v=p[:N]
        for i in range(N):
            q=v[:i]+(v[i]+1,)+v[i+1:]
            for x,y in ((v,q),) if q in P else ():
                S={s for s in itertools.product((0,1),repeat=len(sl)) if x+s in P2 and y+s in P2}
                def reach(s):
                    # slide each slider at most once toward a common setting
                    for g in S:
                        cur={s}
                        for _ in range(len(sl)):
                            cur|={c[:t]+(g[t],)+c[t+1:] for c in cur for t in range(len(sl)) if x+c[:t]+(g[t],)+c[t+1:] in P2}
                        if g in cur:return True
                assert reach(p[N:]); st['steps']+=1
    s=R.choice(sorted(P)); 
    lift=[p for p in P2 if p[:N]==s]
    for l in lift: assert dist(P2,[l],N)==dist(P,[s],N)
print(st)
