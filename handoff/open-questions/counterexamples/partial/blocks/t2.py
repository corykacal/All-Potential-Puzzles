import sys,networkx as nx,time
from networkx.generators.atlas import graph_atlas_g
from findm import *
NM=int(sys.argv[1]); cap=int(sys.argv[2])
tot={}
for G in graph_atlas_g():
    if G.number_of_nodes()<1 or G.number_of_nodes()>NM or not nx.is_connected(G): continue
    Z={p:set(G[p]) for p in G}
    r=least(Z,'free',False,cap,40)
    k=(G.number_of_nodes(), r[0] if r else None)
    key=(G.number_of_nodes(), 'none' if r is None else (r[0] if r[0]!='time' else 'time%d'%r[1]))
    tot.setdefault(key,[]).append(sorted(G.edges()))
    if r is None or r[0]=='time': print(key,sorted(G.edges()),flush=True)
for k in sorted(tot,key=str): print(k,len(tot[k]))
