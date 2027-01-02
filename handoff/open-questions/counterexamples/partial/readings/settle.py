import sys,time
sys.path.insert(0,'handoff/open-questions/counterexamples/partial/readings')
import trees as T
# A: no pruning, every binary tree shape
for n in range(4,9):
    t=time.time(); o=list(range(n)); level=[[frozenset({1})]]
    for x in range(2,n): level=[u for s in level for u in T.insert(s,x)]
    v=min(T.lp(n,s,o) for s in level); print("unpruned",n,"shapes",len(level),"min",v,"formula",min(n//2,n/3+1),"%.0fs"%(time.time()-t),flush=True)
# B: pruned at formula + 1/1000, must now return the formula
for n in (8,9,10):
    t=time.time(); F=min(n//2,n/3+1); print("pruned at F+0.001",n,T.run(n,bound=F+1e-3),"formula",F,"%.0fs"%(time.time()-t),flush=True)
