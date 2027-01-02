import sys;sys.path.insert(0,'handoff/open-questions/counterexamples/lab')
from core import *; import test_free_stations as T
n0=max(n for n in range(1,130000,7) if 16*T.places(n)>=n);print('sampled last n with 16 l>=n',n0)
for n,E in ((1,[]),(2,[]),(3,[(0,1),(0,2),(1,2)]),(3,[(0,1)]),(4,[(0,1),(1,2),(2,3),(0,3)]),(4,list(itertools.combinations(range(4),2))),(4,[(0,1),(0,2),(1,2)])):
    M=T.Machine(n,E);P=poses(M.sizes,lambda i,x,j,y:bool(M.ok(i,x,j,y)))
    S=set(P);nm={p:M.name(p) for p in P}
    pr,st,co=quotient(P,lambda p:nm[p][1] if nm[p][0]=='v' else None)
    print(n,len(E),len(P),pr[:1],sorted(st)==list(range(n)),sorted(t for t,_ in co)==sorted(E),(betti(P) if len(P)<9000 else '-'),graph_b(n,E),flush=True)
