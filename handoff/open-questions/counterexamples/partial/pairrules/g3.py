"""two gates on a base of four switches: search for two meetings that differ by a proper power"""
from pr import *
from itertools import permutations
allv=list(product((0,1),repeat=4));idx={v:i for i,v in enumerate(allv)}
ims=[[idx[tuple(v[p[i]]^f[i] for i in range(4))] for v in allv] for p in permutations(range(4)) for f in product((0,1),repeat=4)]
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==-x:o.pop()
        else:o.append(x)
    return tuple(o)
inv=lambda w:tuple(-x for x in reversed(w))
def power(w):
    w=list(red(w))
    while len(w)>1 and w[0]==-w[-1]: w=w[1:-1]
    L=len(w)
    return any(L%d==0 and w==w[:d]*(L//d) for d in range(1,L//2+1)) if L else False
seen=bytearray(1<<16);bases=0;pairs=0;found=0;gates=0
for m in range(1<<16):
    if seen[m]: continue
    B=[i for i in range(16) if m>>i&1]
    for im in ims: seen[sum(1<<im[b] for b in B)]=1
    R=[allv[i] for i in B]
    if not R or corner(R): continue
    k,_,b=rb1(R)
    if k!=1 or b[0]==0: continue
    bases+=1;S=set(R);f=rule_steps(R)
    tree={R[0]:None};q=[R[0]]
    for x in q:
        for _,y in f(x):
            if y not in tree: tree[y]=x;q.append(y)
    g={};c=0
    for x in R:
        for _,y in f(x):
            if x<y:
                if tree[y]==x or tree[x]==y: g[x,y]=()
                else: c+=1;g[x,y]=(c,)
    ed=lambda a,b:g[a,b] if a<b else inv(g[b,a])
    squares=[]
    for v in R:
        for i,j in combinations(range(4),2):
            if v[i]==0==v[j]:
                a=v[:i]+(1,)+v[i+1:];d=v[:j]+(1,)+v[j+1:];e=a[:j]+(1,)+a[j+1:]
                if a in S and d in S and e in S: squares.append((v,a,e,d))
    while True:
        done=True
        for s in squares:
            w=red(sum((ed(s[t],s[(t+1)%4]) for t in range(4)),()))
            if w:
                done=False;x=next((x for x in w if [abs(y) for y in w].count(abs(x))==1),None)
                if x is None: continue
                p=w.index(x);r=red(inv(w[p+1:]+w[:p]))  # x = r
                sub=lambda u:red(sum((r if y==x else inv(r) if y==-x else (y,) for y in u),()))
                g={k_:sub(u) for k_,u in g.items()};break
        else:
            assert done;break
    gens={abs(x) for w in g.values() for x in w};assert len(gens)==b[0]
    A={}
    for mm in range(1,1<<len(R)):
        P=[R[i] for i in range(len(R)) if mm>>i&1]
        PS=set(P)
        if any(sum(v in PS for v in s)==3 for s in squares): continue
        pot={P[0]:()};q=[P[0]];bad=False
        for x in q:
            for _,y in f(x):
                if y in PS:
                    w=red(pot[x]+ed(x,y))
                    if y not in pot: pot[y]=w;q.append(y)
                    elif pot[y]!=w: bad=True;break
            if bad: break
        if bad or len(pot)<len(P): continue
        gates+=1
        for u in P:
            for v in P:
                if u<v: A.setdefault((u,v),set()).add(red(inv(pot[u])+pot[v]))
    for (u,v),cl in A.items():
        for a in cl:
            for b_ in cl:
                pairs+=1
                if power(red(a+inv(b_))): found+=1
print('bases with a loop',bases,'gate sets',gates,'pairs of ways',pairs,'proper powers',found)
