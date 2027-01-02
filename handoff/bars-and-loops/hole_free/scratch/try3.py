import sys
sys.path.insert(0,'../lab')
import hole_free as H
from collections import Counter
def strong(face):
    R,C=len(face),len(face[0]); wall={(r,c) for r in range(R) for c in range(C) if face[r][c]=='#'}
    st=[w for w in wall if w[0] in(0,R-1) or w[1] in(0,C-1)];seen=set(st)
    while st:
        r,c=st.pop()
        for d in((r+1,c),(r-1,c),(r,c+1),(r,c-1)):
            if d in wall and d not in seen: seen.add(d);st.append(d)
    return seen==wall
def nb(p):
    x,y,z=p
    return((x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1))
def comps(P):
    left=set(P);out=[]
    while left:
        s=left.pop();c={s};st=[s]
        while st:
            for b in nb(st.pop()):
                if b in left:left.remove(b);c.add(b);st.append(b)
        out.append(c)
    return out
for n in range(2,9):
    c=H.complete(n); assert all(strong(f) for f in c)
    P=H.positions(c)
    # test edges are x-moves at (2i,2j); hinge when i==j+1
    lab={}
    parts=[]
    # split P in layers, glue at hinges
    import itertools
    A=comps([p for p in P if p[0]==0])+comps([p for p in P if p[0]==1])
    for k,cc in enumerate(A):
        for p in cc: lab[p]=k
    par=list(range(len(A)))
    def find(a):
        while par[a]!=a:a=par[a]
        return a
    E=[]
    for x,y,z in P:
        if x==0 and (1,y,z) in P:
            i,j=y//2,z//2
            if y%2==0 and z%2==0 and i==j+1: par[find(lab[0,y,z])]=find(lab[1,y,z])
            else: E.append(((0,y,z),(1,y,z)))
    cnt=Counter(tuple(sorted((find(lab[a]),find(lab[b])))) for a,b in E)
    V={find(k) for k in range(len(A))}
    print(n,(len(c[0]),len(c[0][0]),len(c[1][0])),len(P),'stations',len(V),'edges',len(E),'simple complete',len(cnt)==n*(n-1)//2 and set(cnt.values())=={1} and all(a!=b for a,b in cnt))
H.show(H.complete(4)); H.show(H.complete(5))
# punch card
import random
rng=random.Random(1)
for t in range(200):
    p,q=rng.randint(1,5),rng.randint(1,5); M={(i,j) for i in range(p) for j in range(q) if rng.random()<.5}
    c=H.punch_card(p,q,M); P=H.positions(c)
    cc=comps(P); V=len(P);E=sum(b in P for a in P for b in nb(a))//2
    def sq(P):
        n=0
        for x,y,z in P:
            a,b,d=(x+1,y,z) in P,(x,y+1,z) in P,(x,y,z+1) in P
            n+=(a and b and (x+1,y+1,z) in P)+(a and d and (x+1,y,z+1) in P)+(b and d and (x,y+1,z+1) in P)
        return n
    cubes=sum(all((x+a,y+b,z+d) in P for a in(0,1) for b in(0,1) for d in(0,1)) for x,y,z in P)
    chi=V-E+sq(P)-cubes
    # bipartite graph: rows 0..q-1 columns
    import collections
    par=list(range(p+q))
    def f(a):
        while par[a]!=a:a=par[a]
        return a
    for i,j in M: par[f(i)]=f(p+j)
    comp=len({f(a) for a in range(p+q)})
    assert len(cc)==comp and chi==p+q-len(M),(p,q,len(M),len(cc),comp,chi)
    holes=sum(1 for i in range(p) for j in range(q) if (i,j) not in M)
print('punch card ok')
H.show(H.punch_card(3,3,{(0,0),(1,1),(2,2),(0,1)}))
