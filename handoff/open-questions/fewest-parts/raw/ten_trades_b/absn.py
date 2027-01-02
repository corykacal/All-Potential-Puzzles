# abstract rank maps: t trades, each touching six labels; drop d(M)=sum_v corank A_v[M]. Cover 0..K-1?
import sys, itertools
from ortools.sat.python import cp_model
t=int(sys.argv[1]); K=int(sys.argv[2]); tl=float(sys.argv[3]); maxsz=int(sys.argv[4]) if len(sys.argv)>4 else t
def rank(rows):
    rows=list(rows); r=0
    while rows:
        x=rows.pop()
        if x:
            r+=1; b=x&-x
            rows=[y^x if y&b else y for y in rows]
    return r
def types():
    for k in range(1,maxsz+1):
        for S in itertools.combinations(range(t),k):
            prs=list(itertools.combinations(S,2))
            for diag in itertools.product((0,1),repeat=k):
                for off in itertools.product((0,1),repeat=len(prs)):
                    A=[0]*t
                    for i,x in zip(S,diag): A[i]|=x<<i
                    for (i,j),x in zip(prs,off): A[i]|=x<<j; A[j]|=x<<i
                    # connected
                    seen=1<<S[0]; st=[S[0]]
                    while st:
                        i=st.pop()
                        for j in S:
                            if A[i]>>j&1 and not seen>>j&1: seen|=1<<j; st.append(j)
                    if bin(seen).count('1')<k: continue
                    d=[]
                    for M in range(1<<t):
                        m=[i for i in S if M>>i&1]; d.append(len(m)-rank([A[i]&M for i in m]))
                    yield S,tuple(A),d
ty=list(types()); print(len(ty),'types',flush=True)
m=cp_model.CpModel(); x=[m.NewIntVar(0,6,'') for _ in ty]
for i in range(t): m.Add(sum(x[j] for j,(S,A,d) in enumerate(ty) if i in S)==6)
D=[]
for M in range(1<<t):
    v=m.NewIntVar(0,6*t,''); m.Add(v==sum(d[M]*x[j] for j,(S,A,d) in enumerate(ty) if d[M])); D.append(v)
cov=[]
for k in range(1,K):
    L=[]
    for M in range(1,1<<t):
        if 6*bin(M).count('1')<k: continue
        b=m.NewBoolVar(''); m.Add(D[M]==k).OnlyEnforceIf(b); L.append(b); cov.append((M,b))
    m.AddBoolOr(L)
for M in range(1,1<<t): m.AddAtMostOne([b for N,b in cov if N==M])
# symmetry: d({i}) nondecreasing
for i in range(t-1): m.Add(D[1<<i]<=D[1<<i+1])
s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=tl
r=s.Solve(m); print(t,K,s.StatusName(r),round(s.WallTime(),1))
if r in (2,4):
    print('d',[s.Value(v) for v in D])
    for j,(S,A,d) in enumerate(ty):
        if s.Value(x[j]): print(s.Value(x[j]),S,[bin(A[i])[2:].zfill(t)[::-1] for i in S])
