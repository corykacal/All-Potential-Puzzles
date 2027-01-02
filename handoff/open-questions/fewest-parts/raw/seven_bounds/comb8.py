import sys,time
from flows import run
from patch import patches
from sat import odd_torsion
from itertools import permutations
from collections import Counter
S,Fm,v=map(int,sys.argv[1:])
cls={}
for E,c,rs in run(S):
    V=sorted({x for e in E for x in e}); E=[(V.index(a),V.index(b)) for a,b in E]; h=len(V); best=None
    for p in permutations(range(h)):
        for s in (1,-1):
            for k in range(3):
                q=tuple(sorted(((min(p[a],p[b]),max(p[a],p[b])),tuple((s if p[a]<p[b] else -s)*r[(i+k)%3] for i in range(3))) for (a,b),r in zip(E,rs)))
                if best is None or q<best: best=q
    cls.setdefault(best,[h,0])[1]+=1
print('classes',len(cls),[x for x in cls.values()],flush=True)
for H,(h,n) in cls.items():
    H=dict(H)
    if h>v: continue
    ms=[]
    for j in range(3):
        for F in range(1,16):
            if patches(H,h,v,j,F): ms.append(F); break
        else: ms.append(99)
    print(h,n,ms,sum(ms),flush=True)
    if sum(ms)>Fm: continue
    bit={e:1<<i for i,e in enumerate((a,b) for b in range(v) for a in range(b))}
    I=[]
    for j in range(3):
        P=patches(H,h,v,j,Fm-sum(ms)+ms[j]); out={}
        for t,u in P:
            for q in (permutations(range(h,v)) if j else [tuple(range(h,v))]):
                m=list(range(h))+list(q)
                k=sum(bit[min(m[a],m[b]),max(m[a],m[b])] for a,b in u)
                out[k,tuple(sorted(tuple(sorted((m[a],m[b],m[c]))) for a,b,c in t))]=(len(t),[(m[a],m[b],m[c]) for a,b,c in t])
        I.append(sorted(((k[0],)+x for k,x in out.items()),key=lambda z:z[1]))
    print('  patches',[Counter(x[1] for x in i) for i in I],flush=True)
    hits=Counter(); ex={}
    for u0,f0,t0 in I[0]:
        for u1,f1,t1 in I[1]:
            if f0+f1+ms[2]>Fm: break
            if u0&u1: continue
            w=u0|u1
            for u2,f2,t2 in I[2]:
                if f0+f1+f2>Fm: break
                if not u2&w:
                    T=t0+t1+t2; k=(len({x for t in T for x in t}),f0+f1+f2,len({tuple(sorted(t)) for t in T})); hits[k]+=1; ex.setdefault(k,T)
    for k in hits: print('  HIT',k,hits[k],odd_torsion(ex[k]),ex[k],flush=True)
