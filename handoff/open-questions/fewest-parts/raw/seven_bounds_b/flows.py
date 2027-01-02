"""All branch graphs with rows annihilated by (1,2,4) mod 7, by cost = sum(norm-2)."""
import sys
from itertools import product, permutations, combinations
import networkx as nx
from collections import defaultdict
def graphs(mmax):
    lev=[nx.Graph([(0,1)])]; yield from ()
    allg={1:lev}
    for m in range(2,mmax+1):
        buck=defaultdict(list); 
        for G in allg[m-1]:
            n=G.number_of_nodes()
            for a,b in list(combinations(range(n+1),2))+[(n,n+1)]:
                if G.has_edge(a,b) : continue
                K=G.copy(); K.add_edge(a,b)
                key=nx.weisfeiler_lehman_graph_hash(K,iterations=3)
                if any(nx.is_isomorphic(K,L) for L in buck[key]): continue
                buck[key].append(K)
        allg[m]=[g for l in buck.values() for g in l]
    return_=allg
    for m in allg:
        for g in allg[m]:
            if min(d for _,d in g.degree())>=2 and not list(nx.bridges(g)): yield m,g
def rows(norm):
    return [r for r in product(range(-norm,norm+1),repeat=3) if sum(map(abs,r))==norm and (r[0]+2*r[1]+4*r[2])%7==0]
ROW={n:rows(n) for n in range(3,12)}
def rk(M):
    from sympy import Matrix
    return Matrix(M).rank()
def flows(s):
    """yield H dict up to automorphism, color rotation and global sign"""
    for m,g in graphs(s):
        if m>s: continue
        n=g.number_of_nodes(); E=sorted(tuple(sorted(e)) for e in g.edges())
        # order edges so that vertices close early
        seen=set()
        last={}
        for i,(a,b) in enumerate(E): last[a]=i; last[b]=i
        sols=[]
        bal=[[0,0,0] for _ in range(n)]
        cur=[]
        def rec(i,left):
            if i==m:
                if left==0: sols.append(tuple(cur))
                return
            rest=m-i-1
            a,b=E[i]
            for c in range(1,left-rest+1):
                if rest==0 and c!=left: continue
                for r in ROW[c+2]:
                    for j in range(3): bal[a][j]-=r[j]; bal[b][j]+=r[j]
                    if not((last[a]==i and any(bal[a])) or (last[b]==i and any(bal[b]))):
                        cur.append(r); rec(i+1,left-c); cur.pop()
                    for j in range(3): bal[a][j]+=r[j]; bal[b][j]-=r[j]
        rec(0,s)
        if not sols: continue
        auts=[iso for iso in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        S=set(sols); ix={e:i for i,e in enumerate(E)}
        while S:
            x=next(iter(S)); orb=set()
            for p in auts:
                y=[None]*m
                for i,(a,b) in enumerate(E):
                    u,w=p[a],p[b]
                    if u<w: y[ix[u,w]]=x[i]
                    else: y[ix[w,u]]=tuple(-t for t in x[i])
                for rot in range(3):
                    z=tuple(r[rot:]+r[:rot] for r in y)
                    orb.add(z); orb.add(tuple(tuple(-t for t in r) for r in z))
            S-=orb
            cols=[c for c in zip(*x) if any(c)]
            if rk(cols)<len(cols): continue
            yield dict(zip(E,min(orb))),len(cols)
if __name__=='__main__':
    for s in range(3,int(sys.argv[1])+1):
        L=list(flows(s)); 
        from collections import Counter
        print(s,len(L),Counter((max(max(e) for e in H)+1,len(H),k,tuple(sorted(sum(map(abs,r))-2 for r in H.values()))) for H,k in L),flush=True)
        if s<=8:
            for H,k in L: print('  ',H)
