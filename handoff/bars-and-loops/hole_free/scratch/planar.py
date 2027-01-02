import sys
sys.path.insert(0,'../lab')
import hole_free as H, networkx as nx
def graph(P):
    G=nx.Graph();G.add_nodes_from(P)
    for x,y,z in P:
        for q in((x+1,y,z),(x,y+1,z),(x,y,z+1)):
            if q in P:G.add_edge((x,y,z),q)
    return G
for name,c in(('ring',H.two_combs(2,2)),('K33 2x5x5',H.two_combs(3,3)),('K4',H.complete(4)),('K5',H.complete(5))):
    G=graph(H.positions(c)); print(name,G.number_of_nodes(),G.number_of_edges(),'planar',nx.check_planarity(G)[0])
