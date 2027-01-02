import networkx as nx, json
out=[]
for g in nx.graph_atlas_g():
    if g.number_of_nodes()<3 or not nx.is_connected(g) or not nx.check_planarity(g)[0]: continue
    out.append([f"v{a}-v{b}" for a,b in g.edges()])
json.dump(out,open('handoff/open-questions/counterexamples/partial/engines/atlas.json','w')); print(len(out))
