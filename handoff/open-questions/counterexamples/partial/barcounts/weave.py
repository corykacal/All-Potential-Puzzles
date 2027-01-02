from core import *
from collections import deque
import networkx as nx
def board(n,E,side):
    adj=[1<<i for i in range(n)]
    for a,b in E: adj[a]|=1<<b;adj[b]|=1<<a
    com=[(1<<n)-1]*(1<<n)
    for S in range(1,1<<n):
        low=(S&-S).bit_length()-1; com[S]=com[S&(S-1)]&adj[low]
    good=[S for S in range(1,1<<n) if not side or S&~com[S]==0]
    return {(S,T) for S in good for T in good if T&~com[S]==0}
def dist(n,X,s):
    D={s:(0,1)};q=deque([s])
    while q:
        p=q.popleft();d,c=D[p]
        for i in range(n):
            for r in ((p[0]^1<<i,p[1]),(p[0],p[1]^1<<i)):
                if r in X:
                    if r not in D:D[r]=(d+1,c);q.append(r)
                    elif D[r][0]==d+1:D[r]=(d+1,D[r][1]+c)
    return D
def iso(n):
    return [g for g in nx.graph_atlas_g() if g.number_of_nodes()==n]
cnt=0
for n in range(1,7):
    for g in iso(n):
        E=list(g.edges());W=dict(nx.all_pairs_shortest_path_length(g))
        A=nx.to_numpy_array(g,nodelist=range(n)).astype(int)
        tri=any(nx.triangles(g).values());
        c4=any(len(set(g[a])&set(g[b]))>1 for a in g for b in g if a<b)
        want=graph_b(n,E)
        for side in (0,1):
            X=board(n,E,side)
            for u in range(n):
                D=dist(n,X,(1<<u,1<<u));M=A*0
                walk=[1 if i==u else 0 for i in range(n)];wk={0:walk}
                for k in range(1,n): wk[k]=[sum(wk[k-1][i]*A[i][j] for i in range(n)) for j in range(n)]
                for v in range(n):
                    h=(1<<v,1<<v);d=W[u].get(v)
                    if d is None: assert h not in D;continue
                    if u==v: continue
                    if side: assert D[h][0]==4*d; 
                    else: assert D[h]==(2*d+2,6 if d==1 else 2*wk[d][v])
                    if side and not tri: assert D[h][1]==6**d*wk[d][v]
            if n<=5:
                P=[tuple(x>>i&1 for x in p for i in range(n)) for p in X];b=betti(P)+[0]
                same=(b[0],b[1])==want and not any(b[2:])
                assert same==(not tri if side else not(tri or c4)),(E,side,b)
                if n==4 and len(E)==4 and c4 and not tri: print('square, posts inside sides' if side else 'square, crossings only',len(X),b)
                if side and not tri:
                    home={tuple((1<<v)>>i&1 for _ in'ab' for i in range(n)):v for v in range(n)}
                    pr,st,co=quotient(P,home.get);assert not pr and sorted(t for t,_ in co)==sorted(tuple(sorted(e)) for e in E) and all(len(c)==7 and betti(c)==[1] for _,c in co)
        cnt+=1
    print('n',n,'graphs so far',cnt,flush=True)
