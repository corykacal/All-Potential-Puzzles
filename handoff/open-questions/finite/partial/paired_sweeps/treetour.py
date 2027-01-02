import networkx as nx,sys
n=int(sys.argv[1])
for T in nx.nonisomorphic_trees(n+1):
    print(n,*[x for e in T.edges() for x in e])
