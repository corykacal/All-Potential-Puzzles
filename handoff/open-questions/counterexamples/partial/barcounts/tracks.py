from core import *
import random, itertools, networkx as nx, time
from collections import deque
def row(n,E):
    """bars with places (names) and pair rule; own reading of Step 3"""
    E={frozenset(e) for e in E}
    T=[]
    for k in range(n):
        if n==1: T.append(['N']);continue
        t=['S','L','R','N']
        if k<2:t.remove('S')
        if k==0:t.remove('L')
        if k==n-1:t.remove('R')
        T.append(t)
    def ok(a,p,b,q):
        if p=='R' and b==a+1 and q=='L':return False
        if p=='R' and b==a+2 and q=='S':return False
        return not(p==q=='N') or frozenset((a,b)) in E
    return T,ok
def group(n,E,strict=True):
    """returns list of (places, demand sets), rule; subdivides if a triangle"""
    g=nx.Graph();g.add_nodes_from(range(n));g.add_edges_from(E)
    if strict and any(nx.triangles(g).values()):
        E2=[];dem=[{v} for v in range(n)]
        for i,(a,b) in enumerate(E): dem.append({a,b});E2+=[(a,n+i),(b,n+i)]
        N=n+len(E)
    else: N,E2,dem=n,list(E),[{v} for v in range(n)]
    T,ok=row(N,E2);return T,dem,ok,N,len(E2)
# sizes and rule counts
for n in range(2,7):
    for g in nx.graph_atlas_g():
        if g.number_of_nodes()!=n: continue
        T,dem,ok,N,m=group(n,list(g.edges()))
        assert sum(map(len,T))==4*N-4 and max(map(len,T))<=4
        ab=sum(1 for a in range(N) for b in range(a+1,N) for p in T[a] for q in T[b] if not ok(a,p,b,q) and not p==q=='N')
        cc=sum(1 for a in range(N) for b in range(a+1,N) if not ok(a,'N',b,'N'))
        assert ab==2*N-3 and cc==N*(N-1)//2-m
print('sizes and numbers of rules ok for all graphs with 2..6 positions')
# ring of four: once around
T,dem,ok,N,m=group(4,[(0,1),(1,2),(2,3),(3,0)])
P=poses([len(t) for t in T],lambda a,x,b,y:ok(a,T[a][x],b,T[b][y]));S=set(P)
word=lambda p:''.join(T[i][x] for i,x in enumerate(p))
ws='NLLL NLSL NRSL NNSL NNSS NNLS RNLS RNRS RNNS RNNL RRNL RRNN RRRN NRRN NLRN NLLN NLLL'.split()
idx={word(p):p for p in P};assert all(idx[b] in set(nb(idx[a],S)) for a,b in zip(ws,ws[1:]));print('printed play legal, moves',len(ws)-1)
def angle(p):
    s=sorted(i for i in range(4) if T[i][p[i]]=='N')
    if len(s)==1:return 2*s[0]
    return 7 if s==[0,3] else 2*s[0]+1
s=(idx['NLLL'],0);D={s:0};q=deque([s])
while q:
    p,w=q.popleft()
    for r in nb(p,S):
        d=(angle(r)-angle(p)+4)%8-4;t=(r,w+d)
        if abs(t[1])<=8 and t not in D:D[t]=D[p,w]+1;q.append(t)
print('once around needs',D[idx['NLLL'],8],D[idx['NLLL'],-8])
for n in (3,4,5):
    E=list(itertools.combinations(range(n),2));T,dem,ok,N,m=group(n,E,False)
    P=poses([len(t) for t in T],lambda a,x,b,y:ok(a,T[a][x],b,T[b][y]));print('complete graph',n,'without edge bars',betti(P),'graph loops',len(E)-n+1)
# two bars for a ring of three
dx={0:{0},1:set(),2:{2}};dy={0:{0},1:set(),2:{1}};P=[(x,y) for x in range(3) for y in range(3) if (x,y)!=(1,1)]
print('ring of three, demands along the ring',[sorted(dx[x]|dy[y]) for x,y in [(0,1),(0,2),(1,2),(2,2),(2,1),(2,0),(1,0),(0,0)]])
# same shape: random machines
def Bcubes(Gs,legal):
    cells=[[('v',v) for v in range(n)]+[('e',e) for e in E] for n,E in Gs]
    return cells
def bettiB(Gs,legal):
    L={}
    for c in itertools.product(*[[(v,) for v in range(n)]+[tuple(e) for e in E] for n,E in Gs]):
        if all(legal(p) for p in itertools.product(*c)): L.setdefault(sum(len(x)-1 for x in c),[]).append(c)
    if not L:return []
    top=max(L);rk=[0]
    for d in range(1,top+1):
        ix={c:i for i,c in enumerate(L[d-1])};piv={};r=0
        for c in L[d]:
            v=0
            for i,x in enumerate(c):
                if len(x)==2:
                    for y in x:v^=1<<ix[c[:i]+((y,),)+c[i+1:]]
            while v:
                h=v.bit_length()
                if h in piv:v^=piv[h]
                else:piv[h]=v;r+=1;break
        rk.append(r)
    rk.append(0);b=[len(L[d])-rk[d]-rk[d+1] for d in range(top+1)]
    while len(b)>1 and b[-1]==0:b.pop()
    return b
rnd=random.Random(7);t0=time.time();cnt=0;hist={}
atl=[g for g in nx.graph_atlas_g() if 1<=g.number_of_nodes()<=4]
while time.time()-t0<200 and cnt<400:
    k=rnd.choice((1,2,2,2,3));small=[g for g in atl if g.number_of_nodes()<=(3 if k==3 else 4)]
    gs=[rnd.choice(small) for _ in range(k)];Gs=[(g.number_of_nodes(),[tuple(sorted(e)) for e in g.edges()]) for g in gs]
    grp=[group(n,E) for n,E in Gs]
    if sum(g[3] for g in grp)>11: continue
    dens=rnd.choice((.5,.7,.85,.95));un=[[rnd.random()<.95 for _ in range(n)] for n,E in Gs]
    pr={(a,b):[[rnd.random()<dens for _ in range(Gs[b][0])] for _ in range(Gs[a][0])] for a in range(k) for b in range(a+1,k)}
    legal=lambda p:all(un[i][v] for i,v in enumerate(p)) and all(pr[a,b][p[a]][p[b]] for a,b in pr)
    bars=[(i,j) for i in range(k) for j in range(grp[i][3])]
    pl=[[x for x in grp[i][0][j] if x!='N' or all(un[i][v] for v in grp[i][1][j])] for i,j in bars]
    if any(not p for p in pl): P=[]
    else:
        def okk(a,x,b,y):
            (i,j),(c,d)=bars[a],bars[b];p,q=pl[a][x],pl[b][y]
            if i==c:return grp[i][2](j,p,d,q)
            return not(p==q=='N') or all(pr[i,c][v][w] for v in grp[i][1][j] for w in grp[c][1][d])
        P=poses([len(p) for p in pl],okk)
    if len(P)>6000: continue
    # removing place N can leave a bar with a gap: only the last place goes, so places stay neighbours
    a,b=betti(P),bettiB(Gs,legal);assert a==b,(Gs,a,b);cnt+=1;hist[tuple(a)]=hist.get(tuple(a),0)+1
print('random machines with the same ranks in every dimension:',cnt,sorted(hist.items())[:12])
