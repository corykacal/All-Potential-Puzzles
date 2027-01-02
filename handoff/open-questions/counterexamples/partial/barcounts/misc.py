from core import *
import itertools, networkx as nx, math
# round trip
sizes=[8,11,3];A={(0,0),(1,1),(2,2),(0,1),(1,2),(2,0)}
U=[(c,i) for i in range(3) for c in 'akg'][:-1];V=[(c,i) for i in range(3) for c in 'sckg'][:-1]
rows='''. # # . . # . .
. # # . # # . #
. . . . . . . .
. # # . # # . #
. . # . . # . #
. # # . # # . #
. . . . . . . .
. # # . # # . #
. . # . # # . .
. # # . # # . #
. . . . . . . .'''.split('\n')[::-1]
free={(x,y) for y,r in enumerate(rows) for x,c in enumerate(r.split()) if c=='.'}
assert free=={(x,y) for x in range(8) for y in range(11) if U[x][0]=='a' or V[y][0]=='s' or (U[x][0]==V[y][0]=='k' and (U[x][1],V[y][1]) in A)}
def leg(x,y,z): return (x,y) in free and ((z==0 and x not in(2,5)) or (z==2 and y not in(3,7)) or (z==1 and x in(1,4,7) and y in (2,6,10)))
P=[p for p in itertools.product(range(8),range(11),range(3)) if leg(*p)]
S=set(P);print('round trip b',betti(P))
s=(0,2,0);lens=[]
def dfs(path):
    for q in nb(path[-1],S):
        if len(path)>1 and q==path[-2]: continue
        if q==s: lens.append(len(path)); continue
        if q in path: continue
        dfs(path+[q])
import sys;sys.setrecursionlimit(10000)
dfs([s]);print('round trips',lens)
# cube graph contractions
Q=nx.hypercube_graph(3);E=list(Q.edges());res=[]
allk=set()
for m in range(1<<12):
    F=[E[i] for i in range(12) if m>>i&1]
    g=nx.Graph();g.add_nodes_from(Q);g.add_edges_from(F)
    if not nx.is_forest(g): continue
    comp={v:i for i,c in enumerate(nx.connected_components(g)) for v in c}
    R=[tuple(sorted((comp[a],comp[b]))) for i,(a,b) in enumerate(E) if not m>>i&1]
    if any(a==b for a,b in R) or len(set(R))<len(R): continue
    h=nx.Graph(R)
    if not any(nx.is_isomorphic(h,k) for k in res): res.append(h)
print('simple puzzles from the cube:',len(res),[(h.number_of_nodes(),h.number_of_edges()) for h in res])
# law constants
def lb(n): return math.log2(9/8)*(n*n-7*n+18)-12*n+54-2*math.lgamma(n+1)/math.log(2)
bad=[n for n in range(6,20000) if lb(n)<0.169*n*n-2*n*math.log2(n)-14*n]; print('second ineq fails',bad[:3])
print('first n from which lb>=0.16n^2:',max(n for n in range(6,20000) if lb(n)<0.16*n*n)+1)
# window
W=[(x,y,z) for x in range(9) for y in range(9) for z in range(3) if x in(0,4,8) or y in(0,4,8)]
def rd(p):
    x,y,z=p
    if x==4 and ((3<=y<=5 and z==0) or y in(2,6)): return 'a'
    if y==4 and ((3<=x<=5 and z==2) or x in(2,6)): return 'b'
    return {(0,4):'W',(8,4):'E',(4,0):'S',(4,8):'N'}.get((x,y))
pr,st,co=quotient(W,rd);g=nx.Graph([t for t,_ in co]);print('window',pr,betti(W),len(co),nx.is_isomorphic(g,nx.complete_bipartite_graph(3,3)))
# ten cities
R="01 02 03 04 12 13 14 18 23 24 26 27 29 34 36 46 47 48 69 79 89".split();G=nx.Graph([(int(a),int(b)) for a,b in R])
G.add_nodes_from(range(10));kinds={}
atl=[h for h in nx.graph_atlas_g() if h.number_of_nodes()==5]
for c in itertools.combinations(range(10),5):
    h=G.subgraph(c);i=next(i for i,k in enumerate(atl) if nx.is_isomorphic(h,k));kinds.setdefault(i,[]).append(c)
print('ten cities',len(atl),len(kinds),[ (atl[i].number_of_edges(),v) for i,v in kinds.items() if len(v)==1])
for h0,name in ((nx.empty_graph(5),'none'),(nx.complete_graph(5),'all'),(nx.cycle_graph(5),'ring')): print(name,[v for i,v in kinds.items() if nx.is_isomorphic(atl[i],h0)])
# theorem 2 of one_plate : sizes
import math
def size(n,N):
    m=n*(n-1)//2;q=-(-m//N);k=N-2
    mx=0;left=0;base=[m//k+(i<m%k) for i in range(k)]
    for i,a in enumerate(base):
        t=min(a,q);left+=a-t
        own=4*a-(i==k-1)+(i>0)+(i<k-1)
        mx=max(mx,(own+1)*2**t-1)
    v=min(q,left);w=left-v; assert w<=q
    return max(mx,(3*n)*2**v-1,4*2**w-1)
for n in range(2,40):
    m=n*(n-1)//2
    for N in range(3,m+3):
        l=size(n,N);assert l<=4*n*n*2**(m/N) and l>=2**(m/N),(n,N,l)
print('one_plate Theorem 2 sizes ok to n=39')
