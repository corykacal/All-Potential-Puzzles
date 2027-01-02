# Is there one hidden part that serves a rule?  Nodes are faces whose part of the pair hull lies in the rule.
import sys,time,random
from itertools import combinations,product,permutations
def setup(n):
    faces=[]
    for t in product((0,1,2),repeat=n):
        m=0
        for v in range(1<<n):
            if all(x==2 or x==(v>>i&1) for i,x in enumerate(t)): m|=1<<v
        faces.append((sum(x==2 for x in t),m))
    return faces
def hull(n,R):
    Rs=[v for v in range(1<<n) if R>>v&1]; S=0
    pairs={(i,j,v>>i&1,v>>j&1) for v in Rs for i,j in combinations(range(n),2)}
    for v in range(1<<n):
        if all((i,j,v>>i&1,v>>j&1) in pairs for i,j in combinations(range(n),2)): S|=1<<v
    return S
def solve(n,R,faces,tries=20,rng=random.Random(1)):
    S=hull(n,R)
    bags=sorted({m&R for _,m in faces if m&S and not (m&S)&~R},key=lambda b:-bin(b).count('1'))
    mx=[]
    for b in bags:
        if not any(b&~c==0 for c in mx): mx.append(b)
    cubes=[m for _,m in faces if m&~R==0]
    k=len(mx)
    where={c:[i for i in range(k) if c&~mx[i]==0] for c in cubes}
    prs=[(bin(mx[i]&mx[j]).count('1'),i,j) for i,j in combinations(range(k),2) if mx[i]&mx[j]]
    for t in range(tries):
        order=sorted(prs,key=lambda p:(-p[0],rng.random())) if t else sorted(prs,key=lambda p:-p[0])
        comp={c:{i:i for i in where[c]} for c in cubes}; E=[]
        for w,i,j in order:
            I=mx[i]&mx[j]; cs=[c for c in cubes if c&~I==0]
            if all(comp[c][i]!=comp[c][j] for c in cs):
                E.append((i,j))
                for c in cs:
                    d=comp[c]; a,b=d[i],d[j]
                    for x in d:
                        if d[x]==b: d[x]=a
        if all(len(set(comp[c].values()))==1 for c in cubes): return mx,E
    return None
def corner(n,R):
    for d in combinations(range(n),3):
        for v in range(1<<n):
            if any(v>>i&1 for i in d): continue
            m=0
            for g in range(8): m|=1<<(v|sum((g>>k&1)<<d[k] for k in range(3)))
            if bin(R&m).count('1')==7: return True
    return False
def conn(n,R):
    s=R&-R
    while 1:
        t=s
        for v in range(1<<n):
            if s>>v&1:
                for i in range(n): t|=1<<(v^1<<i)
        t&=R
        if t==s: return s==R
        s=t
if __name__=='__main__':
    t0=time.time(); F4=setup(4); seen=bytearray(1<<16); maps=[]
    for p in permutations(range(4)):
        q=[sum((v>>i&1)<<p[i] for i in range(4)) for v in range(16)]
        maps+=[[1<<(x^f) for x in q] for f in range(16)]
    ok=bad=0; worst=[]
    for R in range(1,1<<16):
        if seen[R]: continue
        pl=[v for v in range(16) if R>>v&1]
        for m in maps: seen[sum(m[v] for v in pl)]=1
        if corner(4,R) or not conn(4,R): continue
        if solve(4,R,F4): ok+=1
        else: bad+=1; worst.append(pl)
    print('four switches: served',ok,'not',bad,worst[:5],round(time.time()-t0,1))
    F5=setup(5); ok=bad=0; W=[]
    for x in open('mixed5.txt'):
        R=int(x)
        if solve(5,R,F5): ok+=1
        else: bad+=1; W.append([v for v in range(32) if R>>v&1])
    print('81 classes: served',ok,'not',bad,W[:3],round(time.time()-t0,1))
