import itertools, random, sys, time
from pysat.solvers import Cadical153
def design(n, arcs, mode, ret=False, extra=None):
    """mode 'G': straddle dependencies acyclic per axis; 'C': cyclic class order too"""
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    S=Cadical153()
    A=[[nv() for w in range(3)] for v in range(n)]
    sg=[nv() for v in range(n)]
    def order():
        o={}
        for i in range(n):
            for j in range(i+1,n):
                x=nv(); o[i,j]=x; o[j,i]=-x
        for i,j,k in itertools.permutations(range(n),3): S.add_clause([-o[i,j],-o[j,k],o[i,k]])
        return o
    ht=order()           # acyclic signs: one topological order valid for all colours
    r=[order() for w in range(3)]
    for v in range(n):
        S.add_clause(A[v])
        for a,b in itertools.combinations(A[v],2): S.add_clause([-a,-b])
    out=[[] for _ in range(n)]
    L={(e,w):nv() for e in arcs for w in range(3)}
    for i,j in arcs:
        out[i].append(j)
        S.add_clause([L[(i,j),w] for w in range(3)])
        for w in range(3):
            S.add_clause([-L[(i,j),w],-A[i][w]]); S.add_clause([-L[(i,j),w],-A[j][w]])
            S.add_clause([-A[i][w],-A[j][w],-sg[i],-sg[j],ht[i,j]])
            S.add_clause([-A[i][w],-A[j][w],sg[i],sg[j],ht[i,j]])
    for i in range(n):
        for w in range(3):
            for j,k in itertools.combinations(out[i],2):
                S.add_clause([-L[(i,j),w],-L[(i,k),w],r[w][j,i]])
                S.add_clause([-L[(i,j),w],-L[(i,k),w],r[w][k,i]])
            if len(out[i])==3: S.add_clause([-L[(i,j),w] for j in out[i]])
    if mode=='C':
        for w in range(3):
            for i in range(n):
                for j in range(n):
                    if i!=j: S.add_clause([-A[i][(w+1)%3],-A[j][(w+2)%3],r[w][i,j]])
    if extra: extra(S,A,sg,ht,r,L,nv,out)
    if not S.solve(): return None
    m=set(x for x in S.get_model() if x>0)
    return [next(w for w in range(3) if A[v][w] in m) for v in range(n)],[int(sg[v] in m) for v in range(n)]
if __name__=="__main__":
    from t1 import solve,randreg
    rng=random.Random(5)
    for n in (6,7,8,9,10,12,16,20):
        t=time.time(); c={'T':0,'G':0,'C':0}
        for _ in range(60):
            a=randreg(n,3,rng)
            c['T']+=solve(n,a) is None
            for m in 'GC': 
                if design(n,a,m) is None: 
                    c[m]+=1
        print(n,c,round(time.time()-t,1),flush=True)
    for n in range(6,12):
        b={'G':[],'C':[]}
        for D in itertools.combinations(range(1,n),3):
            a=[(i,(i+d)%n) for i in range(n) for d in D]
            for m in 'GC':
                if design(n,a,m) is None: b[m].append(D)
        print('circ',n,b,flush=True)
