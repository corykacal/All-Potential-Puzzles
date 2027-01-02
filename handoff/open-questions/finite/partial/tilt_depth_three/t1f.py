"""Three-tilt assignment with straight (UVW) and in-plane (UVU) routes.
Certificate: arrival axis a, arrival side s (+1: the last run increases the coordinate),
integer ranks per axis, and per arc ('G',U,V,W) or ('F',U,V,dir) ."""
import itertools, random, sys, time
from pysat.solvers import Cadical153
def solve(n, arcs, free=True, maxfree=None, want=True):
    c=[0]
    def nv(): c[0]+=1; return c[0]
    S=Cadical153(); add=S.add_clause
    arcs=list(arcs); aset=set(arcs)
    A=[[nv() for w in range(3)] for v in range(n)]; sg=[nv() for v in range(n)]
    lt={(w,i,j):nv() for w in range(3) for i in range(n) for j in range(n) if i!=j}  # strict
    F={e:nv() for e in arcs}              # in-plane arc
    EQ={(w,i,j):nv() for w in range(3) for i in range(n) for j in range(i+1,n)}
    eq=lambda w,i,j: EQ[w,min(i,j),max(i,j)]
    FS={(e,w):nv() for e in arcs for w in range(3)}   # free arc shares axis w
    for v in range(n):
        add(A[v])
        for a,b in itertools.combinations(A[v],2): add([-a,-b])
    for w in range(3):
        for i,j in itertools.combinations(range(n),2):
            q=eq(w,i,j); add([lt[w,i,j],lt[w,j,i],q]); add([-lt[w,i,j],-lt[w,j,i]]); add([-q,-lt[w,i,j]]); add([-q,-lt[w,j,i]])
            why=[FS[e,w] for e in ((i,j),(j,i)) if e in aset]
            add([-q]+why)                         # equality only for an in-plane arc
            for w2 in range(w): add([-q,-eq(w2,i,j)])
        for i,j,k in itertools.permutations(range(n),3): add([-lt[w,i,j],-lt[w,j,k],lt[w,i,k]])
        for i in range(n):                          # one partner per axis
            for j,k in itertools.combinations([x for x in range(n) if x!=i],2): add([-eq(w,i,j),-eq(w,i,k)])
    arm={}
    L={(e,w):nv() for e in arcs for w in range(3)}
    for e in arcs:
        i,j=e
        if not free: add([-F[e]])
        add([-F[e]]+[FS[e,w] for w in range(3)])
        for w in range(3):
            add([-FS[e,w],F[e]]); add([-FS[e,w],eq(w,i,j)]); add([-FS[e,w],-A[j][w]])
        add([L[e,w] for w in range(3)])
        for a,b in itertools.combinations(range(3),2): add([-L[e,a],-L[e,b]])
        for w in range(3):
            add([-L[e,w],-A[i][w]])
            add([F[e],-L[e,w],-A[j][w]])           # straight: launch axis is not the arrival axis
            add([-F[e],-A[j][w],L[e,w]])           # in-plane: launch axis is the arrival axis
            add([F[e],-eq(w,i,j)])                 # straight arcs differ on all axes
            # arrival side of straight arcs
            add([F[e],-A[j][w],-sg[j],lt[w,i,j]]); add([F[e],-A[j][w],sg[j],lt[w,j,i]])
            for d in (0,1): arm[e,w,d]=nv()
            add([-L[e,w],arm[e,w,0],arm[e,w,1]]); add([-arm[e,w,0],-arm[e,w,1]])
            for d in (0,1): add([-arm[e,w,d],L[e,w]])
            add([F[e],-arm[e,w,1],lt[w,i,j]]); add([F[e],-arm[e,w,0],lt[w,j,i]])
            # in-plane: h on the arrival side of j; up arm with arrival from below needs i<j
            add([-F[e],-arm[e,w,1],-sg[j],lt[w,i,j]]); add([-F[e],-arm[e,w,0],sg[j],lt[w,j,i]])
    out=[[e for e in arcs if e[0]==i] for i in range(n)]
    for i in range(n):
        for e,f in itertools.combinations(out[i],2):
            for w in range(3):
                for d in (0,1): add([-arm[e,w,d],-arm[f,w,d]])
    # a shared plane line: an in-plane pair may not reuse the arc pair for a straight reverse arc (enforced by F/eq)
    ass=[]
    if maxfree is not None:
        from pysat.card import CardEnc
        ce=CardEnc.atmost(list(F.values()),maxfree,top_id=c[0]); c[0]=max(c[0],ce.nv)
        for cl in ce.clauses: add(cl)
    from cells import violation
    for _ in range(4000):
        if not S.solve(): return None
        m=set(x for x in S.get_model() if x>0)
        a=[next(w for w in range(3) if A[v][w] in m) for v in range(n)]
        rk=[[sum(lt[w,j,i] in m for j in range(n) if j!=i) for i in range(n)] for w in range(3)]
        R={}
        for e in arcs:
            U=next(w for w in range(3) if L[e,w] in m); d=1 if arm[e,U,1] in m else -1
            if F[e] in m:
                sh=next(w for w in range(3) if FS[e,w] in m); R[e]=('F',U,3-U-sh,d)
            else: R[e]=('G',U,3-U-a[e[1]],a[e[1]])
        cert=(a,[1 if sg[v] in m else -1 for v in range(n)],rk,R)
        bad=violation(n,arcs,cert)
        if bad is None: return cert
        cl=[]; pts=set()
        for e in bad:
            pts|=set(e)
            if e[0]==e[1]: continue
            r=R[e]; cl+=[L[e,r[1]],F[e] if r[0]=='F' else -F[e],A[e[1]][a[e[1]]]]+([FS[e,3-r[1]-r[2]],arm[e,r[1],(r[3]+1)//2]] if r[0]=='F' else [])
        for w in range(3):
            for i,j in itertools.combinations(sorted(pts),2): cl.append(next(q for q in (lt[w,i,j],lt[w,j,i],eq(w,i,j)) if q in m))
        add([-q for q in set(cl)])
    raise RuntimeError('too many rounds')
