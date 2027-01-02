import sys,time
sys.path.insert(0,'handoff/open-questions/counterexamples/partial/readings')
import trees as T
def interval(s,leaves):
    L=sorted(leaves); k=len(L); return sum((L[a] in s)!=(L[(a+1)%k] in s) for a in range(k))==2
mode=sys.argv[1]; ins=T.insert
if mode=="planar":
    def f(splits,x):
        for t in ins(splits,x):
            lv=set().union(*t)|{0}
            if all(interval(s,lv) for s in t): yield t
    T.insert=f
for n in map(int,sys.argv[2:]):
    t=time.time(); F=min(n//2,n/3+1)
    v,c=T.run(n) if mode=="planar" else T.run(n,bound=F)
    print(mode,n,"formula",F,"found",v,"LPs",c,"%.0fs"%(time.time()-t),flush=True)
