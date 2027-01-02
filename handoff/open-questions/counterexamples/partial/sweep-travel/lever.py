from itertools import combinations
def solve(n,req,count=True):
    lab=range(1,n+1); P=[frozenset(p) for p in combinations(lab,2)]; idx={p:i for i,p in enumerate(P)}
    best=99;cnt=0
    for r in range(n+1):
        for U in combinations(lab,r):
            # each required triple gives a set of candidate pairs, hitting set
            cl=[]
            bad=False
            for T in req:
                o=[idx[frozenset(T)-{i}] for i in T if i in U]
                if not o: bad=True;break
                cl.append(sum(1<<x for x in o))
            if bad: continue
            if n<=6:
                res=mincount(len(P),cl,best-r)
                if res:
                    m,c=res
                    if r+m<best: best=r+m;cnt=c
                    elif r+m==best: cnt+=c
            else:
                m=sat(len(P),cl); best=min(best,r+m)
    return best,cnt
def mincount(k,cl,lim):
    # minimum hitting set size and number
    for s in range(0,lim+1):
        c=sum(1 for V in combinations(range(k),s) if (lambda m:all(m&x for x in cl))(sum(1<<v for v in V)))
        if c: return s,c
    return None
def sat(k,cl):
    from ortools.sat.python import cp_model
    M=cp_model.CpModel(); x=[M.NewBoolVar(str(i)) for i in range(k)]
    for c in cl: M.AddBoolOr([x[i] for i in range(k) if c>>i&1])
    M.Minimize(sum(x)); s=cp_model.CpSolver(); s.parameters.num_workers=1; assert s.Solve(M)==cp_model.OPTIMAL
    return int(s.ObjectiveValue())
t=lambda s:[tuple(map(int,x)) for x in s.split()]
even=t('124 126 136 145 156 234 235 246 256 346 356 456'); odd=t('124 126 135 146 156 234 236 245 256 346 356 456')
al=list(combinations(range(1,7),3)); Lacc=t('123 124 125 134 136 156 235 236 246 345'); H=[T for T in al if T==(1,2,3) or len(set(T)&{1,2,3})==1]
L=[T for T in al if T not in Lacc]
for nm,r in [('even',even),('odd',odd),('both',sorted(set(even)|set(odd))),('H',H),('L',L),('all',al)]: print(nm,solve(6,r))
for n in(7,8): 
    # by symmetry only |U| matters
    best=99
    lab=range(1,n+1);P=[frozenset(p) for p in combinations(lab,2)];idx={p:i for i,p in enumerate(P)}
    for r in range(n-2,n+1):
        U=set(range(1,r+1)); cl=[sum(1<<idx[frozenset(T)-{i}] for i in T if i in U) for T in combinations(lab,3)]
        if 0 in cl: continue
        best=min(best,r+sat(len(P),cl))
    print(n,best,n+(n-1)**2//4)
