# first sanity test: two combs give K_{m,n}
def nbrs(p):
    for i in range(3):
        for d in (-1,1):
            q=list(p);q[i]+=d;yield tuple(q)
def comps(S):
    S=set(S);out=[]
    while S:
        s=S.pop();c={s};q=[s]
        while q:
            a=q.pop()
            for b in nbrs(a):
                if b in S:S.remove(b);c.add(b);q.append(b)
        out.append(c)
    return out
def K(m,n):
    Rxy={(0,y) for y in range(2*m-1)}|{(1,2*i) for i in range(m)}
    Rxz={(1,z) for z in range(2*n-1)}|{(0,2*j) for j in range(n)}
    P={(x,y,z) for x,y in Rxy for x2,z in Rxz if x==x2}
    return P
for m in range(1,6):
    for n in range(1,6):
        P=K(m,n)
        V=len(P);E=sum((x+1,y,z) in P for x,y,z in P)+sum((x,y+1,z) in P for x,y,z in P)+sum((x,y,z+1) in P for x,y,z in P)
        F=sum(all(q in P for q in((x+1,y,z),(x,y+1,z),(x+1,y+1,z))) for x,y,z in P)+sum(all(q in P for q in((x+1,y,z),(x,y,z+1),(x+1,y,z+1))) for x,y,z in P)+sum(all(q in P for q in((x,y,z+1),(x,y+1,z),(x,y+1,z+1))) for x,y,z in P)
        assert F==0
        assert len(comps(P))==1
        assert E-V+1==(m-1)*(n-1),(m,n,E-V+1)
print('ok')
