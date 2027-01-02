import itertools,math,collections,networkx as nx
from networkx.generators.atlas import graph_atlas_g
def vecs(k,L):
    if k==0: return [()] if L==0 else []
    return [(x,)+v for x in range(-L,L+1) for v in vecs(k-1,L-abs(x))]
def smith_last(rows,k):
    A=[list(r) for r in rows];res=1;n=len(A);c=0
    last=1
    while c<k:
        piv=[(abs(A[i][j]),i,j) for i in range(c,n) for j in range(c,k) if A[i][j]]
        if not piv:return 0
        while True:
            v,i,j=min((abs(A[i][j]),i,j) for i in range(c,n) for j in range(c,k) if A[i][j])
            A[c],A[i]=A[i],A[c]
            for r in A:r[c],r[j]=r[j],r[c]
            p=A[c][c];dirty=False
            for i in range(c+1,n):
                f=A[i][c]//p
                if f:A[i]=[x-f*y for x,y in zip(A[i],A[c])]
                dirty|=A[i][c]!=0
            for j in range(c+1,k):
                f=A[c][j]//p
                if f:
                    for r in A:r[j]-=f*r[c]
                dirty|=A[c][j]!=0
            if dirty:continue
            bad=next((i for i in range(c+1,n) for j in range(c+1,k) if A[i][j]%p),None)
            if bad is None:break
            A[c]=[x+y for x,y in zip(A[c],A[bad])]
        last=abs(A[c][c]);c+=1
    return last
S=7;out=collections.defaultdict(set)
for G in graph_atlas_g():
    m=G.number_of_edges();
    if not 3<=m<=S or min(dict(G.degree()).values(),default=0)<2: continue
    E=list(G.edges());F=nx.minimum_spanning_edges(G,data=False);T=set(map(frozenset,F))
    ch=[e for e in E if frozenset(e) not in T];tr=[e for e in E if frozenset(e) in T]
    H=nx.Graph(tr);coef=[]
    for e in tr: # tree edge = signed sum of chords through cut
        H.remove_edge(*e);A=nx.node_connected_component(H,e[0]);H.add_edge(*e)
        # net flow out of A is zero: +e + sum(chords leaving) - entering =0
        coef.append([(-1 if (u in A and v not in A) else 1 if (v in A and u not in A) else 0) for u,v in ch])
    c=len(ch)
    for k in range(1,c+1):
        V={L:vecs(k,L) for L in range(3,S-m+4)}
        for ex in itertools.product(range(S-m+1),repeat=c):
            if sum(ex)>S-m: continue
            for rows in itertools.product(*[V[3+x] for x in ex]):
                if next(x for x in rows[0] if x)<0: continue
                cost=sum(3+x-2 for x in ex);full=list(rows);good=True
                for co in coef:
                    r=tuple(sum(a*b[j] for a,b in zip(co,rows)) for j in range(k));L=sum(map(abs,r))
                    if L<3: good=False;break
                    cost+=L-2;full.append(r)
                    if cost>S: good=False;break
                if not good: continue
                d=smith_last(full,k)
                if d:
                    while d%2==0:d//=2
                    if d>1: out[cost].add(d)
print({k:sorted(v) for k,v in sorted(out.items())})
