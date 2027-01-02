"""Brute-force: every simple graph with edge degrees d>=3, sum(d-2)=7, rows of 3 colours."""
import sys, itertools
from networkx.generators.atlas import graph_atlas_g
import numpy as np
def rows(d):
    r=range(-d,d+1)
    return [t for t in itertools.product(r,repeat=3) if sum(map(abs,t))<=d and (sum(t)-d)%2==0 and (t[0]+2*t[1]+4*t[2])%7==0]
def comps(m,s):
    if m==0:
        if s==0: yield ()
        return
    for a in range(1,s-m+2):
        for r in comps(m-1,s-a): yield (a,)+r
R={d:rows(d) for d in range(3,11)}
def run(S):
    out=[]; 
    for G in graph_atlas_g():
        m=G.number_of_edges()
        if not 1<=m<=S or min(dict(G.degree).values())<2 or m-G.number_of_nodes()<2-3: continue
        E=sorted(tuple(sorted(e)) for e in G.edges); 
        last={v:max(i for i,e in enumerate(E) if v in e) for v in G}
        for c in comps(m,S):
            par={v:0 for v in G}
            for e,a in zip(E,c):
                for v in e: par[v]^=a&1
            # sum over incident d = even? each triangle at v uses two edges at v
            if any(par.values()): continue
            bal={v:(0,0,0) for v in G}; cur=[]
            def go(i):
                if i==m:
                    if np.linalg.matrix_rank(np.array(cur))==3: out.append((tuple(E),c,tuple(cur)))
                    return
                u,w=E[i]
                for r in R[c[i]+2]:
                    bu,bw=bal[u],bal[w]
                    nu=tuple(x-y for x,y in zip(bu,r)); nw=tuple(x+y for x,y in zip(bw,r))
                    if (last[u]==i and any(nu)) or (last[w]==i and any(nw)): continue
                    bal[u],bal[w]=nu,nw; cur.append(r); go(i+1); cur.pop(); bal[u],bal[w]=bu,bw
            go(0)
    return out
if __name__=="__main__":
    for S in range(3,int(sys.argv[1])+1):
        o=run(S); print(S,len(o),sorted({(len({v for e in E for v in e}),len(E),c) for E,c,_ in o})[:40])
        if S==7:
            print(sum(all(sum(map(abs,r))==x+2 for r,x in zip(rs,c)) for E,c,rs in o)); print(o[0])
