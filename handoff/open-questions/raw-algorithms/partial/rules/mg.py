import pickle, itertools
from rule_kinds import *
def is_median_graph_set(n, pts):
    """Abstract test: the induced subgraph of the n-cube on pts, each component
    is a median graph (every triple has a unique median)."""
    pts=set(pts)
    # distances within induced graph per component
    adj={p:[p^(1<<i) for i in range(n) if p^(1<<i) in pts] for p in pts}
    comps=components((n, sum(1<<p for p in pts)))
    for comp in comps:
        comp=list(comp)
        D={}
        for s in comp:
            d={s:0}; q=[s]
            for x in q:
                for y in adj[x]:
                    if y not in d: d[y]=d[x]+1; q.append(y)
            D[s]=d
        for a,b,c in itertools.combinations(comp,3):
            meds=[m for m in comp if D[a][m]+D[m][b]==D[a][b] and D[b][m]+D[m][c]==D[b][c] and D[a][m]+D[m][c]==D[a][c]]
            if len(meds)!=1: return False
    return True
def mg(r): return is_median_graph_set(r[0], members(r))
if __name__=='__main__':
    K = pickle.load(open('p4closure.pkl','rb'))
    bad=[r for r in K if not mg(r)]
    print('K size',len(K),'non-median-graph members',bad)
    esc=[(3,126),(3,127),(3,189),(3,191),(3,239),(3,254)]
    print([ (r, mg(r)) for r in esc])
