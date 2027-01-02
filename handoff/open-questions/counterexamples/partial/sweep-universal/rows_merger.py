import itertools, random
def orders(n,links):
    B=[('b',i) for i in range(len(links))]; S=list(range(n)); hi=lambda e:max(links[e])
    o1=B+S
    o2=[]
    for s in S[::-1]:
        o2.append(s); o2+=[('b',e) for e in range(len(links)) if hi(e)==s]
    return [o1,o2,S+B,S+B[::-1]]
def run(n,links,act,queries,r):
    m=len(links)
    O=orders(n,links); nrow=1+max(r,3); O=O+[O[2]]*(nrow-4)
    rk=[]
    for j in range(r):
        vals=sorted({a[j] for a in act}|{q[j] for q in queries}); rk.append({v:i+1 for i,v in enumerate(vals)})
    R=max([max(x.values()) for x in rk]+[1]); L=R+1; D=4*(n+m+1)*L
    first=list(range(n))+[('b',e) for e in range(m)]; arms=[('a',e,t) for e in range(m) for t in links[e]]
    rows=[]
    for i,o in enumerate(O):
        w={x:L*(k+1)+(D//2 if i==0 else 0) for k,x in enumerate(o)}
        g=i-1 if 1<=i<=r else None
        for a in arms:
            _,e,t=a; z=rk[g][act[e][g]] if g is not None and t==max(links[e]) else 0
            w[a]=D-max(w[t],w[('b',e)])-R+z
        rows.append((w,g))
    st=first+arms; tot=0
    for q in queries:
        lim=[D if g is None else D-R+rk[g][q[g]] for w,g in rows]
        for (w,g),c in zip(rows,lim):
            for x in st:
                assert 0<=w[x]<=c,('single',x,w[x],c)
        for x,y in itertools.combinations(st,2):
            ok=all(w[x]+w[y]<=c for (w,g),c in zip(rows,lim))
            a=y if y in arms else None
            want=False
            if a is not None and x in first:
                _,e,t=a
                want = x==t or (x==('b',e) and (t==min(links[e]) or all(act[e][j]<=q[j] for j in range(r))))
            assert ok==want,(n,links,act,q,x,y,ok,want); tot+=1
    return tot
random.seed(3); tot=0;c=0
for _ in range(3000):
    n=random.randint(1,5); r=random.randint(1,5); m=0 if n<2 else random.randint(0,6)
    links=[tuple(sorted(random.sample(range(n),2))) for _ in range(m)]
    act=[tuple(random.randint(0,2) for _ in range(r)) for _ in links]; qs=[tuple(random.randint(0,2) for _ in range(r)) for _ in range(3)]
    tot+=run(n,links,act,qs,r); c+=1
print('merger ok',c,tot)
