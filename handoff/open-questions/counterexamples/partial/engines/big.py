import networkx as nx, random, json
from scipy.spatial import Delaunay
import numpy as np
r=np.random.default_rng(1);out=[]
for n in (10,15,20,30,40):
  for _ in range(6):
    t=Delaunay(r.random((n,2)));g=nx.Graph();[g.add_edges_from([(s[0],s[1]),(s[1],s[2]),(s[0],s[2])]) for s in t.simplices]
    es=list(g.edges());r.shuffle(es)
    for e in es[:int(r.random()*n)]:
        g.remove_edge(*e)
        if not nx.is_biconnected(g): g.add_edge(*e)
    out.append([f"v{a}-v{b}" for a,b in g.edges()])
json.dump(out,open('handoff/open-questions/counterexamples/partial/engines/atlas2.json','w'))
