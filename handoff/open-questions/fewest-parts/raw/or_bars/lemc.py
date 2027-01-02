from itertools import product,combinations
# vars 0=i,1=j,2=l ; literal (v,b) ; pair clause forbids (v,b),(w,c)
pairs=[((v,b),(w,c)) for v,w in combinations(range(3),2) for b in (0,1) for c in (0,1)]
poses=list(product((0,1),repeat=3))
fullmask=[sum(1<<n for n,(a,c) in enumerate(pairs) if p[a[0]]==a[1] and p[c[0]]==c[1]) for p in poses]
def miss(v): # poses of other two
    o=[w for w in range(3) if w!=v]; out=[]
    for x in product((0,1),repeat=2):
        d=dict(zip(o,x))
        m=sum(1<<n for n,(a,c) in enumerate(pairs) if a[0] in d and c[0] in d and d[a[0]]==a[1] and d[c[0]]==c[1])
        out.append((d,m))
    return out
M=[miss(v) for v in range(3)]
def go(need_all):  # need_all: set of vars critical at every p
    bad=0;ex=None
    for D in range(1<<12):
        alive=[p for p,m in zip(poses,fullmask) if not m&D]
        if not all(any(p[v]==1 for p in alive) for v in range(3)): continue
        got=set(); cnt=0; seen=[]
        for U in product((0,1,2,3),repeat=3): # blocked values bits per var: bit b set: value b blocked
            if any(all(not U[v]>>p[v]&1 for v in range(3)) for p in alive): continue
            A=[]
            for v in range(3):
                A.append([d for d,m in M[v] if not m&D and all(not U[w]>>d[w]&1 for w in d)])
            if not all(A[v] for v in need_all): continue
            for v in range(3):
                for d in A[v]:
                    for w in d:
                        if d[w]==1: got.add((v,w))
                if A[v]: got.add((v,v))
        if len(got)==9: bad+=1; ex=D
    return bad,ex
print('i,j full:',go([0,1])); print('only i full',go([0])); print('all',go([0,1,2]))
