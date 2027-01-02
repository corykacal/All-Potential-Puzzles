from itertools import product, combinations
cells=list(product(range(3),repeat=2))
def adj(a,b): return abs(a[0]-b[0])+abs(a[1]-b[1])==1
def comps(s):
    s=set(s);c=0
    while s:
        c+=1;st=[s.pop()]
        while st:
            x=st.pop()
            for y in [y for y in s if adj(x,y)]: s.remove(y);st.append(y)
    return c
def root(c,r):
    lo,hi=0.0,5.0
    for _ in range(80):
        m=(lo+hi)/2
        if m**3<c*m+2*r: lo=m
        else: hi=m
    return hi
subs=[s for k in (1,2,3) for s in combinations(range(3),k)]
res={}
for bits in range(1,512):
    R=[cells[i] for i in range(9) if bits>>i&1]
    if len(R)>7 or comps(R)!=1: continue
    for Zi in subs:
        for Zj in subs:
            Z=[x for x in R if x[0] in Zi and x[1] in Zj]
            if not any(sum(y[0]==v for y in R)<3 and sum(y[1]==u for y in R)<3 for v,u in Z): continue
            rest=[x for x in R if x not in Z and not any(adj(x,y) for y in Z)]
            key=(comps(Z),len(rest))
            if key not in res: res[key]=(R,Zi,Zj)
for k in sorted(res,key=lambda k:-root(*k))[:12]: print(k,round(root(*k),4),res[k])
print('case A',12**(1/3))
