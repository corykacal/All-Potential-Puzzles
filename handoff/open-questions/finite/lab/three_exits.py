"""Three tilts per arc for directed graphs with at most three exits and three entrances.

Searches for a certificate: an arrival axis and side for every pad, a place on every axis, and for every arc a
straight route (three different axes) or an in-plane route (first and last run on one axis, pads in one plane).
`violation` checks the route table conditions of research/tilt/three_exits.md and `good` opens the cells and slides
the bead cell by cell from every pad. Needs python-sat.

    python3 three_exits.py N < list      one line of N out-masks per graph, prints certificates for three_exits_check
"""
import itertools, sys, time
from pysat.solvers import Cadical153, Glucose4

def build(n,arcs,cert,P=12):
    a,s,rk,R=cert
    # assign real coordinates: ranks plus private in-plane heights
    ex=[[] for _ in range(3)]
    for e,r in R.items():
        if r[0]=='F':
            U,d=r[1],r[3]; i,j=e; side=s[j]   # side=+1: last run increases U, so h below j
            yi,yj=rk[U][i],rk[U][j]
            if side==1: h=(yi+.5 if yi<yj else None) if d==1 else min(yi,yj)-.5
            else: h=(yi-.5 if yi>yj else None) if d==-1 else max(yi,yj)+.5
            assert h is not None
            ex[U].append((h,e))
    maps=[];H={}
    for w in range(3):
        keys=sorted([(r,()) for r in set(rk[w])]+[(h,e) for h,e in ex[w]])
        mp={k:P*(t+1) for t,k in enumerate(keys)}; maps.append(mp)
        for h,e in ex[w]: H[e]=mp[h,e]
    pads=[tuple(maps[w][rk[w][v],()] for w in range(3)) for v in range(n)]
    cells=set(pads)
    def run(p,q,cap):
        w=[t for t in range(3) if p[t]!=q[t]]; assert len(w)==1,(p,q); w=w[0]
        d=1 if q[w]>p[w] else -1; x=list(p)
        if cap: y=list(p); y[w]-=d; cells.add(tuple(y))
        while True:
            cells.add(tuple(x))
            if tuple(x)==q: break
            x[w]+=d
    for e in arcs:
        i,j=e; r=R[e]; p=pads[i]; q=pads[j]; x=list(p); st=[p]
        if r[0]=='G': seq=[(r[1],q[r[1]]),(r[2],q[r[2]]),(r[3],q[r[3]])]
        else: seq=[(r[1],H[e]),(r[2],q[r[2]]),(r[1],q[r[1]])]
        for w,val in seq: x[w]=val; st.append(tuple(x))
        assert st[-1]==q
        for t in range(3): run(st[t],st[t+1],t>0)
    return cells,pads
def corners(n,arcs,cert,P=12):
    """pads and the four corner points and axes of every route"""
    cells,pads=None,None
    a,s,rk,R=cert; H={}; maps=[]
    for w in range(3):
        keys=[(r,()) for r in set(rk[w])]
        for e,r in R.items():
            if r[0]=='F' and r[1]==w:
                i,j=e; u,v=rk[w][i],rk[w][j]
                keys.append(((u+.5 if r[3]==1 else min(u,v)-.5) if s[j]==1 else (u-.5 if r[3]==-1 else max(u,v)+.5),e))
        mp={k:P*(t+1) for t,k in enumerate(sorted(keys))}; maps.append(mp)
        for k in keys:
            if k[1]: H[k[1]]=mp[k]
    pads=[tuple(maps[w][rk[w][v],()] for w in range(3)) for v in range(n)]; rt={}
    for e in arcs:
        r=R[e]; q=pads[e[1]]; x=list(pads[e[0]]); pt=[tuple(x)]
        seq=[(r[1],q[r[1]]),(r[2],q[r[2]]),(r[3],q[r[3]])] if r[0]=='G' else [(r[1],H[e]),(r[2],q[r[2]]),(r[1],q[r[1]])]
        for w,val in seq: x[w]=val; pt.append(tuple(x))
        rt[e]=(pt,[w for w,_ in seq])
    return pads,rt
def violation(n,arcs,cert):
    """None if the route table conditions hold, else the arcs involved in one failure.
    1. Two runs on one line that share a point are launches from one pad in opposite directions or arrivals at one pad in one direction.
    2. A run that contains a pad starts or ends there. No run contains a bend in the direction that its route does not use there."""
    pads,rt=corners(n,arcs,cert); L={}
    key=lambda c,w:(w,)+tuple(c[t] for t in range(3) if t!=w)
    for e,(pt,ax) in rt.items():
        for t in range(3):
            w=ax[t]; p,q=pt[t][w],pt[t+1][w]; L.setdefault(key(pt[t],w),[]).append((min(p,q),max(p,q),t,e,q>p))
    for v in L.values():
        for x,y in itertools.combinations(v,2):
            if max(x[0],y[0])>min(x[1],y[1]): continue
            if x[2]==y[2]==0 and x[3][0]==y[3][0] and x[4]!=y[4]: continue
            if x[2]==y[2]==2 and x[3][1]==y[3][1] and x[4]==y[4]: continue
            return x[3],y[3]
    for i in range(n):
        for w in range(3):
            for x in L.get(key(pads[i],w),[]):
                if x[0]<=pads[i][w]<=x[1] and not (x[2]==0 and x[3][0]==i or x[2]==2 and x[3][1]==i): return x[3],(i,i)
    for e,(pt,ax) in rt.items():
        for t in (1,2):
            w=3-ax[t-1]-ax[t]
            for x in L.get(key(pt[t],w),[]):
                if x[0]<=pt[t][w]<=x[1]: return e,x[3]
    return None
def table(n,arcs,cert): return violation(n,arcs,cert) is None
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def returns(cells,pads,i):
    """first returns: {j:(length, number of shortest words)}"""
    ix={p:k for k,p in enumerate(pads)}
    lev={pads[i]:1}; seen={pads[i]}; out={}; dep=0
    while lev:
        dep+=1; nx={}
        for p,c in lev.items():
            for d in D:
                q=p
                while True:
                    t=(q[0]+d[0],q[1]+d[1],q[2]+d[2])
                    if t not in cells: break
                    q=t
                if q in ix and q!=pads[i]:
                    k=ix[q]
                    if k not in out or out[k][0]==dep: out[k]=(dep,out.get(k,(0,0))[1]+c)
                elif q not in seen: nx[q]=nx.get(q,0)+c
        seen|=set(nx); lev=nx
    return out
def good(n,arcs,cert):
    cells,pads=build(n,arcs,cert)
    return all(returns(cells,pads,i)=={j:(3,1) for a,j in arcs if a==i} for i in range(n)),len(cells)
def search(n, arcs, free=True, maxfree=None):
    """certificate (arrival axes, arrival sides, ranks, routes) with at most maxfree in-plane arcs, or None"""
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
    if maxfree is not None:
        from pysat.card import CardEnc
        ce=CardEnc.atmost(list(F.values()),maxfree,top_id=c[0]); c[0]=max(c[0],ce.nv)
        for cl in ce.clauses: add(cl)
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
class Straight:
    """one solver for all graphs on n pads with straight routes only, the arcs are assumptions"""
    def __init__(s,n):
        s.n=n; c=[0]
        def nv(): c[0]+=1; return c[0]
        S=s.S=Glucose4(incr=False); add=S.add_clause; R=range(n)
        s.x={(i,j):nv() for i in R for j in R if i!=j}
        s.A=[[nv() for w in range(3)] for v in R]; s.sg=[nv() for v in R]; s.lt={}
        for w in range(3):
            for i in R:
                for j in range(i+1,n): q=nv(); s.lt[w,i,j]=q; s.lt[w,j,i]=-q
            for i,j,k in itertools.permutations(R,3): add([-s.lt[w,i,j],-s.lt[w,j,k],s.lt[w,i,k]])
        s.L={(i,j,w):nv() for i,j in s.x for w in range(3)}
        for v in R:
            add(s.A[v])
            for a,b in itertools.combinations(s.A[v],2): add([-a,-b])
        for (i,j),x in s.x.items():
            add([-x]+[s.L[i,j,w] for w in range(3)])
            for w in range(3):
                l=s.L[i,j,w]; add([-l,x]); add([-l,-s.A[i][w]]); add([-l,-s.A[j][w]])
                add([-x,-s.A[j][w],-s.sg[j],s.lt[w,i,j]]); add([-x,-s.A[j][w],s.sg[j],s.lt[w,j,i]])
        for i in R:
            for j,k in itertools.combinations([v for v in R if v!=i],2):
                for w in range(3):
                    a,b=s.L[i,j,w],s.L[i,k,w]
                    add([-a,-b,s.lt[w,j,i],s.lt[w,k,i]]); add([-a,-b,s.lt[w,i,j],s.lt[w,i,k]])
    def solve(s,arcs):
        if not s.S.solve(assumptions=[s.x[e] for e in arcs]): return None
        m=s.S.get_model(); val=lambda q:(m[abs(q)-1]>0)==(q>0); R=range(s.n)
        a=[next(w for w in range(3) if val(s.A[v][w])) for v in R]
        rk=[[sum(val(s.lt[w,j,i]) for j in R if j!=i) for i in R] for w in range(3)]
        return a,[1 if val(s.sg[v]) else -1 for v in R],rk,{(i,j):('G',u,3-u-a[j],a[j]) for i,j in arcs for u in [next(w for w in range(3) if val(s.L[i,j,w]))]}
def line(n,rows,cert):
    a,s,rk,R=cert; o=[n]+list(rows)+a+s+rk[0]+rk[1]+rk[2]
    for i in range(n):
        for j in range(n):
            if rows[i]>>j&1:
                r=R[i,j]; o+= [0,r[1],r[2],0] if r[0]=='G' else [1,r[1],r[2],r[3]]
    return ' '.join(map(str,o))
if __name__=="__main__":
    n=int(sys.argv[1]); p,q=(int(sys.argv[2]),int(sys.argv[3])) if len(sys.argv)>3 else (0,1)
    S=Straight(n); t=time.time(); tot=0; hard=[]; 
    for c,l in enumerate(sys.stdin):
        if c%q!=p: continue
        rows=tuple(map(int,l.split())); tot+=1
        arcs=[(i,j) for i in range(n) for j in range(n) if rows[i]>>j&1]
        r=S.solve(arcs); k=0
        while r is None or (k and not (table(n,arcs,r) and good(n,arcs,r)[0])):
            k+=1
            if k>14: break
            r=search(n,arcs,maxfree=k)
        if k: hard.append((k,rows))
        print(line(n,rows,r) if k<=14 else f'{n} FAIL {rows}')
    print('n',n,'graphs',tot,'not straight',len(hard),'seconds',round(time.time()-t,1),file=sys.stderr)
    for h in hard[:60]: print('  ',h,file=sys.stderr)
