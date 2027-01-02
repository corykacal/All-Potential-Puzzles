from test_twelve_trades import *
n,core,tr,w=TWELVE
C={b:resolve(n,f)[1] for b,f in corners(TWELVE)}
import itertools
def poly(v):
    out=[]
    for S in itertools.product((0,1),repeat=4):
        c=sum((-1)**(sum(S)-sum(b))*(C[b][v]-1) for b in C if all(x<=y for x,y in zip(b,S)))
        if c: out.append((c,''.join(l for l,s in zip('xyzw',S) if s) or '1'))
    return out
for v in range(12): print(v,poly(v), [C[b][v]-1 for b in C])
def links(f):
    r=[]
    for v in range(12):
        nb={}
        for t in f:
            if v in t:
                a,b=[u for u in t if u!=v]; nb.setdefault(a,[]).append(b); nb.setdefault(b,[]).append(a)
        seen=set();cy=[]
        for a in sorted(nb):
            if a in seen: continue
            c=[a];seen.add(a);x=a
            while True:
                y=next((u for u in nb[x] if u not in seen),None)
                if y is None:break
                c.append(y);seen.add(y);x=y
            cy.append(''.join('%x'%u for u in c))
        r.append(cy)
    return r
fs=dict(corners(TWELVE))
for b in [(0,0,0,0),(1,1,1,1)]: print(b); [print('%x'%v,l) for v,l in enumerate(links(fs[b]))]
# components of core under edge adjacency; short orientation reversing cycles in core
import networkx as nx
c=triples(core); G=nx.Graph(); G.add_nodes_from(c)
for a,b in combinations(c,2):
    if len(set(a)&set(b))==2: G.add_edge(a,b)
print([len(x) for x in nx.connected_components(G)])
S=Sets(c); side={}
for t in sorted(c):
    for i in range(3):
        e=t[:i]+t[i+1:]
        if e in side: o,h=side[e]; S.join(t,o,-h*(-1)**i)
        else: side[e]=(t,(-1)**i)
print(len(S.roots()),S.odd)
def sg(t,e): return (-1)**[t[:i]+t[i+1:] for i in range(3)].index(e)
best=None
for cyc in nx.simple_cycles(G,length_bound=11):
    m=1
    for a,b in zip(cyc,cyc[1:]+cyc[:1]):
        e=tuple(sorted(set(a)&set(b))); m*=-sg(a,e)*sg(b,e)
    if m==-1 and (best is None or len(cyc)<len(best)): best=cyc
print(best and [''.join('%x'%v for v in t) for t in best])
