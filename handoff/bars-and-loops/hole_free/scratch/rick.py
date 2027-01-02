R=["o.ooo","o...o","ooooo","o...o","ooo.o"]
n=5
S={(i,j) for i in range(n) for j in range(n) if R[i][j]=='o'}
P={(x,y,z) for x in range(n) for y in range(n) for z in range(n) if (x,y) in S and (y,z) in S and (z,x) in S}
def nb(p):
    for i in range(3):
        for d in(-1,1):
            q=list(p);q[i]+=d;yield tuple(q)
left=set(P);comps=[]
while left:
    s=left.pop();c={s};q=[s]
    while q:
        a=q.pop()
        for b in nb(a):
            if b in left:left.remove(b);c.add(b);q.append(b)
    comps.append(c)
print([len(c) for c in comps])
C=max(comps,key=len)
deg={p:[q for q in nb(p) if q in C] for p in C}
# prune leaves
core=set(C)
while True:
    L=[p for p in core if sum(q in core for q in deg[p])<=1]
    if not L:break
    core-=set(L)
print(len(C),len(core))
s=min(core);path=[s];prev=None;cur=s
while True:
    nx=[q for q in deg[cur] if q in core and q!=prev]
    prev,cur=cur,nx[0]
    if cur==s:break
    path.append(cur)
print(len(path));print(path)
for name,f in(('xy',lambda p:(p[0],p[1])),('yz',lambda p:(p[1],p[2])),('zx',lambda p:(p[2],p[0]))):
    T={f(p) for p in core};print(name,len(T));print('\n'.join(''.join('o' if (i,j) in T else '.' for j in range(n)) for i in range(n)))
