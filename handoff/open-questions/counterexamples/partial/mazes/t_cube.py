import itertools,random,time,sys
from collections import Counter,deque
from core import *
def pocket(p,q,M,sheet=False):   # written from the text of the note, not from its program
    X,Y,Z=2*p+3,4*p-1,3*q-1;e=[2*p+1-2*i for i in range(p)]
    xy={(0,y) for y in range(2*p-1)}
    for x in range(1,X):
        for i in range(p):
            xy|={(x,2*i)} if x<e[i] else {(x,y) for y in range(2*i,2*i+2*p+1)} if x==e[i] else {(x,2*i+2*p)}
    xz=set()
    for j in range(q):
        for x in range(2*p+2):
            xz|={(x,3*j),(x,3*j+1)} if x in(0,2) else {(x,3*j+1)} if x==1 else {(x,3*j)}
    xz|={(2*p+2,z) for z in range(3*q-2)}
    yz={(y,3*j) for y in range(2*p) for j in range(q)}|{(2*i,3*j+1) for i,j in M}|{(y,z) for y in range(2*p,4*p-1) for z in range(3*q-2)}
    if sheet:
        xy|={(X,2*p)}|{(X+1,y) for y in range(2*p,4*p-1)};xz|={(X,0)}|{(X+1,z) for z in range(3*q-2)}
    return [X+2*sheet,Y,Z],{(0,1):xy,(0,2):xz,(1,2):yz}
def parts(S):
    S=set(S);o=[]
    while S:
        s=S.pop();c={s};st=[s]
        while st:
            p=st.pop()
            for i in range(len(p)):
                for d in(-1,1):
                    q=p[:i]+(p[i]+d,)+p[i+1:]
                    if q in S:S.discard(q);c.add(q);st.append(q)
        o.append(c)
    return o
def nbr(p):
    for i in range(len(p)):
        for d in(-1,1): yield p[:i]+(p[i]+d,)+p[i+1:]
def check(p,q,M):
    s,f=pocket(p,q,M)
    for (a,b),F in f.items():
        assert not loose(F,s[a],s[b]) and len(parts(F))==1
    P=legal(s,f);assert len(P)==4*p*p*q+5*p*q-2*p-q+3*len(M)
    d=cubes(P);assert len(d)<=2
    cor={(1,2*i,3*j+1):(i,j) for i,j in M};assert set(cor)<=P
    st=parts(P-set(cor));own={}
    for k,c in enumerate(st):
        assert sum((t in c) for v in c for t in nbr(v))//2==len(c)-1   # a tree
        for v in c:own[v]=k
    row={own[0,0,3*j]:('r',j) for j in range(q)};col={own[2*p+2,2*i+2*p,0]:('c',i) for i in range(p)}
    name={**row,**col};assert len(name)==p+q==len(st)
    for v,(i,j) in cor.items():
        assert {name[own[t]] for t in nbr(v) if t in P}=={('r',j),('c',i)} and sum(t in P for t in nbr(v))==2
    return P
if __name__=='__main__':
    n=0
    for p in range(1,5):
        for q in range(1,5):
            if p*q>9:continue
            T=list(itertools.product(range(p),range(q)))
            for m in (range(1<<(p*q)) if p*q<=8 else random.Random(0).sample(range(512),120)):
                check(p,q,[T[k] for k in range(p*q) if m>>k&1]);n+=1
    print(n,'tables: faces in one piece, stations are trees, corridors join the right row and column, no square')
    # shadows of the cube with a sheet
    R=random.Random(1);k=0
    for _ in range(60):
        p,q=R.randint(1,4),R.randint(1,4);M={(i,j) for i in range(p) for j in range(q) if R.random()<.5}
        M|={(i,R.randrange(q)) for i in range(p)};M|={(R.randrange(p),j) for j in range(q)}
        s,f=pocket(p,q,M,True);P=legal(s,f);b=betti(P)
        g=betti(legal(*pocket(p,q,M)));assert b==g
        d=[c for l in cubes(P) for c in l]
        for (a,c),F in f.items():
            sh={((v[a],v[c]),tuple((0 if t==a else 1) for t in D if t in(a,c))) for v,D in d}
            assert sh=={x for l in cubes(F) for x in l},(p,q,M,a,c);assert not loose(F,s[a],s[c]) and betti(F)==[1]
        k+=1
    print(k,'cubes with a sheet: the three shadows are the whole faces and are contractible')
    # three positions of x with loose walls
    for n in range(1,6):
        for _ in range(12):
            E=[e for e in itertools.combinations(range(n),2) if R.random()<.5];M={(v,v) for v in range(n)}|set(E)
            Y=3*n-1
            xy={(x,y) for x in range(3) for y in range(Y) if x==0 or y%3==1 or(x==2 and y%3==0)}
            xz={(x,z) for x in range(3) for z in range(Y) if x==2 or z%3==1 or(x==0 and z%3==0)}
            yz={(y,z) for y in range(Y) for z in range(Y)}-{(3*i+1,3*j+1) for i in range(n) for j in range(n) if (i,j) not in M}
            P=legal([3,Y,Y],{(0,1):xy,(0,2):xz,(1,2):yz});b=(betti(P)+[0])
            import networkx as nx
            G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(E);c=nx.number_connected_components(G)
            assert b[0]==c and b[1]==len(E)-n+c and len(b)<=3
            assert len({i for i,j in loose(yz,Y,Y)})<=n-1
    print('three positions of x with loose walls: parts and loops agree for 60 graphs, loose cells in at most n-1 lines')
