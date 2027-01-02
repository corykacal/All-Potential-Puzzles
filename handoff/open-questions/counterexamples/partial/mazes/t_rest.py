import itertools,re
from fractions import Fraction as Q
from core import *
from t_cube import pocket,parts,nbr
import networkx as nx
def graph(P):
    G=nx.Graph();G.add_nodes_from(P);G.add_edges_from((p,q) for p in P for q in nbr(p) if q in P);return G
def core2(G):
    G=nx.Graph(G)
    while True:
        l=[v for v in G if G.degree(v)<=1]
        if not l:return G
        G.remove_nodes_from(l)
def smooth(G):
    M=nx.MultiGraph(G)
    for v in list(M):
        if M.degree(v)==2 and len(list(M.neighbors(v)))==2:
            a,b=M.neighbors(v);M.remove_node(v);M.add_edge(a,b)
    return M
# combs
for p in range(2,5):
    for q in range(2,5):
        Y,Z=2*p-1,2*q-1
        xy={(x,y) for x in(0,1) for y in range(Y) if x==0 or y%2==0};xz={(x,z) for x in(0,1) for z in range(Z) if x==1 or z%2==0}
        P=legal([2,Y,Z],{(0,1):xy,(0,2):xz});b=betti(P);assert b==[1,(p-1)*(q-1)]
        if p==q==3:
            assert len(P)==30;c=core2(graph(P));assert not nx.check_planarity(c)[0]
for n in range(2,8):
    Y=max(2*n-3,1)
    xy={(x,y) for x in(0,1) for y in range(Y) if x==0 or y%2==0};xz={(x,z) for x in(0,1) for z in range(Y) if x==1 or z%2==0}
    yz={(y,z) for y in range(Y) for z in range(Y) if y<=z+2};assert not loose(yz,Y,Y)
    P=legal([2,Y,Y],{(0,1):xy,(0,2):xz,(1,2):yz});d=cubes(P)
    # contract vertex i = column i and row i-1 joined at their crossing
    assert len(d)<=2
    lab={}
    for (x,y,z) in P: lab[x,y,z]=('r',z//2) if x==0 else ('c',y//2)
    H=nx.MultiGraph()
    for x,y,z in P:
        if x==0 and (1,y,z) in P:
            a,b=z//2+1,y//2
            if a!=b:H.add_edge(a,b)
    assert sorted(H.nodes)==list(range(n)) and H.number_of_edges()==n*(n-1)//2 and nx.Graph(H).number_of_edges()==n*(n-1)//2
    if n==4: print('K4 in 2x5x5:',len(P),'positions',betti(P))
print('combs and K2..K7 fine')
t=open('research/universal/hole_free_small.md').read().split('~~~')
def draw(block):
    L=[l for l in block.split('\n') if re.search('[o#]{3}',l) and 'down' not in l]
    return L
def triple(block):
    L=[re.split(r'\s{3,}',l) if 0 else l for l in draw(block)]
    col=[m.start() for m in re.finditer(r'\w down',[l for l in block.split('\n') if 'down' in l][0])]
    F=[]
    for k,c in enumerate(col):
        e=col[k+1] if k+1<len(col) else None
        rows=[l[c:e].strip() for l in L];rows=[r for r in rows if r]
        F.append(({(r,k2) for r,s in enumerate(rows) for k2,ch in enumerate(s) if ch=='o'},len(rows),len(rows[0])))
    return F
def report(name,F):
    (a,X,Y),(b,X2,Z),(c,Y2,Z2)=F;assert (X,Y,Z)==(X2,Y2,Z2)
    for f,h,w in F:
        assert not loose(f,h,w)
    P=legal([X,Y,Z],{(0,1):a,(0,2):b,(1,2):c});pt=sorted(parts(P),key=len)
    sq=[any({(r,k),(r+1,k),(r,k+1),(r+1,k+1)}<=f for r in range(h) for k in range(w)) for f,h,w in F]
    S=smooth(core2(graph(pt[-1])))
    print(name,(X,Y,Z),'positions',len(P),'parts',[len(q) for q in pt],'betti',betti(P),'faces connected',[len(parts(f))==1 for f,_,_ in F],'rooms',sq,'branch degrees',sorted(d for _,d in S.degree()),'edges',S.number_of_edges(),'simple K4',len(S)==4 and nx.is_isomorphic(nx.Graph(S),nx.complete_graph(4)) and S.number_of_edges()==6)
report('two loops',triple(t[1]))
L=draw(t[3]);f={(r,k) for r,s in enumerate(L) for k,ch in enumerate(s) if ch=='o'}
report('corridor ring',[(f,5,5),({(x,z) for z,x in f},5,5),(f,5,5)])
report('corridor K4',triple(t[5]))
# trefoil: count colourings of a diagram taken from the positions themselves
M={(i,i) for i in range(5)}|{(i,(i+2)%5) for i in range(5)}
def det(M,p,q):
    P=legal(*pocket(p,q,M));G=core2(graph(P));assert nx.is_connected(G) and all(d==2 for _,d in G.degree())
    c=nx.cycle_basis(G)[0];n=len(c);e1,e2=Q(1,997),Q(1,7919*31)
    # look along a direction near x
    pr=[(Q(y)+e1*x+e1*e2*z,Q(z)+e2*x+e2*e2*y,Q(x)) for x,y,z in c]
    cr=[]
    for i in range(n):
        for j in range(i+2,n):
            if i==0 and j==n-1:continue
            a,b,u,v=pr[i],pr[(i+1)%n],pr[j],pr[(j+1)%n]
            r=(b[0]-a[0],b[1]-a[1]);s=(v[0]-u[0],v[1]-u[1]);D=r[0]*s[1]-r[1]*s[0]
            if D==0:continue
            w=(u[0]-a[0],u[1]-a[1]);t1=(w[0]*s[1]-w[1]*s[0])/D;t2=(w[0]*r[1]-w[1]*r[0])/D
            if 0<t1<1 and 0<t2<1:
                h1=a[2]+t1*(b[2]-a[2]);h2=u[2]+t2*(v[2]-u[2]);assert h1!=h2
                cr.append((i+t1,j+t2) if h1>h2 else (j+t2,i+t1))
            else: assert not(t1 in(0,1) and 0<=t2<=1)
    if not cr:return 1,0
    und=sorted(u for _,u in cr);m=len(cr)
    import bisect
    arc=lambda s:bisect.bisect(und,s)%m
    import sympy
    A=sympy.zeros(m,m)
    for r,(o,u) in enumerate(cr):
        k=und.index(u);A[r,arc(o)]+=2;A[r,k]-=1;A[r,(k+1)%m]-=1
    return abs(A[:-1,:-1].det()),m
print('trefoil table: size',pocket(5,5,M)[0],len(legal(*pocket(5,5,M))),'positions, determinant and crossings',det(M,5,5))
print('two by two table:',det({(0,0),(0,1),(1,0),(1,1)},2,2))
