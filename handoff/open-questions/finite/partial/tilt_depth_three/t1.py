import itertools, random, sys, time
from pysat.solvers import Cadical153
def solve(n, arcs, extra=None, want=True):
    """arcs list (i,j). returns (a, sign, launch, ranks) or None"""
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    S=Cadical153()
    A=[[nv() for w in range(3)] for v in range(n)]
    sg=[nv() for v in range(n)]
    lt={}
    for w in range(3):
        for i in range(n):
            for j in range(i+1,n):
                x=nv(); lt[w,i,j]=x; lt[w,j,i]=-x
    L={(e,w):nv() for e in arcs for w in range(3)}
    for v in range(n):
        S.add_clause(A[v])
        for a,b in itertools.combinations(A[v],2): S.add_clause([-a,-b])
    for w in range(3):
        for i,j,k in itertools.permutations(range(n),3):
            S.add_clause([-lt[w,i,j],-lt[w,j,k],lt[w,i,k]])
    for e in arcs:
        i,j=e
        S.add_clause([L[e,w] for w in range(3)])
        for w in range(3):
            S.add_clause([-L[e,w],-A[i][w]]); S.add_clause([-L[e,w],-A[j][w]])
            S.add_clause([-A[j][w],-sg[j],lt[w,i,j]])
            S.add_clause([-A[j][w],sg[j],lt[w,j,i]])
    out=[[] for _ in range(n)]
    for i,j in arcs: out[i].append(j)
    for i in range(n):
        for j,k in itertools.combinations(out[i],2):
            for w in range(3):
                S.add_clause([-L[(i,j),w],-L[(i,k),w],lt[w,j,i],lt[w,k,i]])
                S.add_clause([-L[(i,j),w],-L[(i,k),w],lt[w,i,j],lt[w,i,k]])
    if extra: extra(S,A,sg,lt,L,nv,out)
    if not S.solve(): return None
    m=set(x for x in S.get_model() if x>0)
    val=lambda x:(x in m) if x>0 else (-x not in m)
    a=[next(w for w in range(3) if A[v][w] in m) for v in range(n)]
    la={e:next(w for w in range(3) if L[e,w] in m) for e in arcs}
    rk=[[sum(val(lt[w,j,i]) for j in range(n) if j!=i) for i in range(n)] for w in range(3)]
    return a,[1 if sg[v] in m else -1 for v in range(n)],la,rk
def randreg(n,d,rng,recip=True):
    while True:
        ps=[]
        ok=True
        s=set()
        for _ in range(d):
            for t in range(2000):
                p=list(range(n)); rng.shuffle(p)
                if all(p[i]!=i and (i,p[i]) not in s and (recip or (p[i],i) not in s) for i in range(n)) and (recip or all(p[p[i]]!=i for i in range(n))):
                    break
            else: ok=False;break
            s|={(i,p[i]) for i in range(n)}
        if ok: return sorted(s)
if __name__=="__main__":
    rng=random.Random(1)
    # circulants on 7..11
    for n in range(4,12):
        bad=[]
        for D in itertools.combinations(range(1,n),3):
            arcs=[(i,(i+d)%n) for i in range(n) for d in D]
            if solve(n,arcs) is None: bad.append(D)
        print("circ",n,bad,flush=True)
    for n in (4,5,6,7,8,9,10,12,15,20):
        f=0;t=time.time()
        for _ in range(60):
            arcs=randreg(n,3,rng)
            if solve(n,arcs) is None: f+=1; print(n,arcs)
        print("rand",n,f,time.time()-t,flush=True)
