import sys,random,itertools
sys.path.insert(0,'../lab')
import hole_free as H
from collections import defaultdict,Counter
def strong(face):
    R,C=len(face),len(face[0]); wall={(r,c) for r in range(R) for c in range(C) if face[r][c]=='#'}
    st=[w for w in wall if w[0] in(0,R-1) or w[1] in(0,C-1)];seen=set(st)
    while st:
        r,c=st.pop()
        for d in((r+1,c),(r-1,c),(r,c+1),(r,c-1)):
            if d in wall and d not in seen: seen.add(d);st.append(d)
    return seen==wall
def comps2(face):
    R,C=len(face),len(face[0]); o={(r,c) for r in range(R) for c in range(C) if face[r][c]=='o'};n=0
    while o:
        n+=1;st=[o.pop()]
        while st:
            r,c=st.pop()
            for d in((r+1,c),(r-1,c),(r,c+1),(r,c-1)):
                if d in o:o.remove(d);st.append(d)
    return n
def nb(p):
    x,y,z=p
    return((x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1))
def squares(P):
    n=0
    for x,y,z in P:
        a,b,c=(x+1,y,z) in P,(x,y+1,z) in P,(x,y,z+1) in P
        n+=(a and b and (x+1,y+1,z) in P)+(a and c and (x+1,y,z+1) in P)+(b and c and (x,y+1,z+1) in P)
    return n
def quotient(P,cuts):
    left=set(P)-set(cuts);lab={};k=0;tree=True
    while left:
        s=left.pop();st=[s];c=[s]
        while st:
            a=st.pop()
            for b in nb(a):
                if b in left:left.remove(b);st.append(b);c.append(b)
        cs=set(c);E=sum(b in cs for a in c for b in nb(a))//2
        tree&=(E==len(c)-1)
        for a in c:lab[a]=k
        k+=1
    edges=[]
    for p in cuts:
        q=[b for b in nb(p) if b in P]; assert len(q)==2 and all(b in lab for b in q),(p,q)
        edges.append((lab[q[0]],lab[q[1]]))
    return k,lab,edges,tree
def check(n,E,two):
    k,marks,simple=H.table(n,E)
    cube=H.graph_cube(n,E,two)
    assert all(strong(f) for f in cube) and all(comps2(f)==1 for f in cube)
    P=H.positions(cube); assert squares(P)==0
    X=len(cube[0]); t=2 if two else 1
    # test poses at level t
    first=[y for y,s in enumerate(cube[0][1]) if s=='o']; last=[y for y,s in enumerate(cube[0][-1]) if s=='o']
    assert len(first)==len(last)==k
    cuts=[(t,first[i],3*j+1) for i,j in simple]
    K,lab,edges,tree=quotient(P,cuts)
    assert tree and K==k,(K,k)
    name={}
    for i in range(k): name[lab[X-1,last[i],0]]=i
    assert len(name)==k
    got=Counter(tuple(sorted((name[a],name[b]))) for a,b in edges); want=Counter(tuple(sorted(e)) for e in simple)
    assert got==want
    return [len(cube[0]),len(cube[0][0]),len(cube[1][0])],len(P)
rng=random.Random(5)
for nm,(n,E) in H.EXAMPLES.items():
    for two in(0,1): print(nm,two,check(n,E,two))
for t in range(400):
    n=rng.randint(1,7);m=rng.randint(0,12);E=[(rng.randrange(n),rng.randrange(n)) for _ in range(m)]
    check(n,E,t%2)
print('random ok')
for p in range(1,6):
    for q in range(1,6):
        c=H.two_combs(p,q);assert all(strong(f) for f in c)
