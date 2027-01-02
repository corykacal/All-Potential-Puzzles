"""SAT search: W x H board, L levels, three bars with pair rules, no legal square, reading by a graph G.
usage: sat_board.py n W H [edges|K] [-L 3]"""
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def solve(W,H,n,edges,L=3,sym=True,verbose=True,limit=None,solver='cadical153',squares=False,extra=None):
    cnt=[0]; cl=[]
    def new():
        cnt[0]+=1; return cnt[0]
    X=range(W);Y=range(H);Z=range(L)
    A={(x,k):new() for x in X for k in Z}
    B={(y,k):new() for y in Y for k in Z}
    R={(x,y):new() for x in X for y in Y}
    pos=[(x,y,k) for x in X for y in Y for k in Z]
    P={p:new() for p in pos}
    add=cl.append
    for (x,y,k) in pos:
        p=P[x,y,k]
        add([-p,A[x,k]]);add([-p,B[y,k]]);add([-p,R[x,y]]);add([p,-A[x,k],-B[y,k],-R[x,y]])
    def up(p,i,d=1):
        q=list(p);q[i]+=d;q=tuple(q);return q if q in P else None
    if not squares:
        for p in pos:
            for i,j in ((0,1),(0,2),(1,2)):
                a=up(p,i);b=up(p,j)
                if a and b:
                    c=up(a,j)
                    add([-P[p],-P[a],-P[b],-P[c]])
    # labels: subset of stations, size 1 station, size 2 corridor
    l={(p,i):new() for p in pos for i in range(n)}
    C={p:new() for p in pos}
    E=set(tuple(sorted(e)) for e in edges); m=len(E)
    for p in pos:
        ls=[l[p,i] for i in range(n)]
        for i in range(n): add([-l[p,i],P[p]])
        add([-P[p]]+ls); add([-C[p],P[p]])
        for i,j in itertools.combinations(range(n),2):
            add([-l[p,i],-l[p,j],C[p]])
            if (i,j) not in E: add([-l[p,i],-l[p,j]])
            for k in range(j+1,n): add([-l[p,i],-l[p,j],-l[p,k]])
        for i in range(n): add([-C[p]]+[l[p,j] for j in range(n) if j!=i])
    steps=[(p,up(p,i)) for p in pos for i in range(3) if up(p,i)]
    par={}; 
    for p,q in steps: par[p,q]=new(); par[q,p]=new()   # par[p,q]: q is the parent of p
    nb={p:[] for p in pos}
    for p,q in steps: nb[p].append(q);nb[q].append(p)
    root={(p,i):new() for p in pos for i in range(n)}
    ex={e:{} for e in E}; en={e:{} for e in E}
    for p,q in steps:
        for a,b in ((p,q),(q,p)):
            add([-par[a,b],P[a]]);add([-par[a,b],P[b]])
            for i in range(n):
                # comparable sets; equal when same size
                add([-P[a],-P[b],-l[a,i],l[b,i],C[a]]); add([-P[a],-P[b],-l[a,i],l[b,i],-C[b]])
            # parent edge: same place, or corridor ij with parent in station i (lower)
            # a station never has a corridor as parent
            add([-par[a,b],C[a],-C[b]])
            # corridor a=ij with station b as parent: b must be lower index
            for i,j in itertools.combinations(range(n),2):
                if (i,j) in E: add([-par[a,b],C[b],-l[a,i],-l[a,j],l[b,i]])
            # non-parent step: must be an exit: a corridor ij, b station j
            for (i,j) in E:
                v=new(); ex[i,j][a,b]=v   # exit from corridor a to station j at b
                add([-v,l[a,i]]);add([-v,l[a,j]]);add([-v,C[a]]);add([-v,-C[b]]);add([-v,l[b,j]]);add([-v,P[b]])
                # step between corridor ij and station j is an exit
                add([-l[a,i],-l[a,j],-P[b],C[b],-l[b,j],v])
        # same place or (corridor,lower) -> exactly one is parent
        add([-par[p,q],-par[q,p]])
        for i in range(n):
            add([-P[p],-P[q],-l[p,i],-l[q,i],-C[p],-C[q],par[p,q],par[q,p]])
            add([-P[p],-P[q],C[p],C[q],par[p,q],par[q,p]])
        for a,b in ((p,q),(q,p)):
            for (i,j) in E:
                add([-l[a,i],-l[a,j],-P[b],C[b],-l[b,i],par[a,b]])
                v=new(); en[i,j][a,b]=v
                add([-l[a,i],-l[a,j],-P[b],C[b],-l[b,i],v])
                add([-v,l[a,i]]);add([-v,l[a,j]]);add([-v,l[b,i]]);add([-v,-C[b]]);add([-v,P[b]])
                add([-ex[i,j][a,b],-par[a,b]]); 
    for p in pos:
        ps=[par[p,q] for q in nb[p]]
        for a,b in itertools.combinations(ps,2): add([-a,-b])
        rs=[root[p,i] for i in range(n)]
        for r in rs:
            for a in ps: add([-r,-a])
        add([-P[p]]+ps+rs)
        for i in range(n): add([-root[p,i],l[p,i]]);add([-root[p,i],-C[p]])
    def amo(lits):
        c=CardEnc.atmost(lits=lits,bound=1,top_id=cnt[0],encoding=EncType.ladder if len(lits)>6 else EncType.pairwise)
        cnt[0]=max(cnt[0],c.nv); cl.extend(c.clauses)
    for i in range(n):
        ls=[root[p,i] for p in pos]; add(ls); amo(ls)
    for e in E:
        ls=list(ex[e].values()); add(ls); amo(ls)
        ls=list(en[e].values()); add(ls); amo(ls)
    # root = first pose of the station in scan order? use this to order labels when sym (complete graph only)
    if sym and len(E)==n*(n-1)//2:
        seen=[None]*n
        prev=[None]*n
        for p in pos:
            # first occurrence order of stations
            cur=[]
            for i in range(n):
                s=new(); cur.append(s)
                t=new()  # station i at p
                add([-t,l[p,i]]);add([-t,-C[p]]);add([t,-l[p,i],C[p]])
                if prev[i] is None: add([-s,t]);add([s,-t])
                else: add([-s,t,prev[i]]);add([s,-t]);add([s,-prev[i]])
                if i>0:
                    if prev[i-1] is None: add([-t])
                    else: add([-t,prev[i-1]])
            prev=cur
    if extra: extra(locals())
    t0=time.time()
    S=Solver(name=solver,bootstrap_with=cl)
    it=0
    while True:
        it+=1
        r=S.solve()
        if not r:
            if verbose: print(f"{W}x{H}x{L} n={n} UNSAT iters {it} {time.time()-t0:.1f}s",flush=True)
            S.delete(); return None
        M=S.get_model(); val=lambda v:M[v-1]>0
        # directed cycles among parents
        pa={}
        for p in pos:
            for q in nb[p]:
                if val(par[p,q]): pa[p]=q
        state={};cyc=[]
        for p in pos:
            path=[];q=p
            while q is not None and q not in state:
                state[q]=p;path.append(q);q=pa.get(q)
            if q is not None and state.get(q)==p and q in path:
                cyc.append(path[path.index(q):])
        if not cyc:
            if verbose: print(f"{W}x{H}x{L} n={n} SAT iters {it} {time.time()-t0:.1f}s",flush=True)
            out=dict(A=[[k for k in Z if val(A[x,k])] for x in X],B=[[k for k in Z if val(B[y,k])] for y in Y],
                R=[[int(val(R[x,y])) for x in X] for y in Y],lab={p:tuple(i for i in range(n) if val(l[p,i])) for p in pos if val(P[p])})
            S.delete(); return out
        for c in cyc:
            S.add_clause([-par[c[t],c[(t+1)%len(c)]] for t in range(len(c))])
            c=c[::-1]
            S.add_clause([-par[c[t],c[(t+1)%len(c)]] for t in range(len(c))])
def show(o,W,H,L=3):
    print('cols',[''.join(map(str,a)) for a in o['A']]);
    for y in reversed(range(H)):
        print(''.join('.' if o['R'][y][x] else '#' for x in range(W)),' ',''.join(map(str,o['B'][y])).ljust(L),'  ',
          '   '.join(' '.join(''.join(map(str,o['lab'].get((x,y,k),'-'))).rjust(2) for x in range(W)) for k in range(L)))
def check(W,H,n,edges,o,L=3):
    A,B,R=o['A'],o['B'],o['R']
    pose={(x,y,k) for x in range(W) for y in range(H) for k in range(L) if R[y][x] and k in A[x] and k in B[y]}
    assert pose==set(o['lab'])
    nb=lambda p:[q for q in ((p[0]+1,p[1],p[2]),(p[0]-1,p[1],p[2]),(p[0],p[1]+1,p[2]),(p[0],p[1]-1,p[2]),(p[0],p[1],p[2]+1),(p[0],p[1],p[2]-1)) if q in pose]
    for p in pose:
        N=nb(p)
        for a,b in itertools.combinations(N,2):
            if sum(abs(s-t) for s,t in zip(a,b))==2 and any(a[i]!=b[i] for i in range(3)):
                common=[c for c in nb(a) if c in nb(b) and c!=p]
                assert not common,('square',p,a,b,common)
    places={}
    for p,s in o['lab'].items(): places.setdefault(s,set()).add(p)
    E=set(map(tuple,edges))
    assert set(places)=={(i,) for i in range(n)}|E
    for s,S in places.items():
        st=[next(iter(S))];seen={st[0]}
        while st:
            for q in nb(st.pop()):
                if q in S and q not in seen: seen.add(q);st.append(q)
        assert seen==S; assert sum(q in S for p in S for q in nb(p))==2*(len(S)-1)
    cr={}
    for p in pose:
        for q in nb(p):
            a,b=o['lab'][p],o['lab'][q]
            if a!=b:
                assert len(a)+len(b)==3 and set(a)&set(b); 
                if len(a)==2: cr[a,b]=cr.get((a,b),0)+1
    assert len(cr)==2*len(E) and set(cr.values())=={1}
    return len(pose)
if __name__=='__main__':
    n,W,H=map(int,sys.argv[1:4])
    L=int(sys.argv[5]) if len(sys.argv)>5 else 3
    ed=list(itertools.combinations(range(n),2))
    if len(sys.argv)>4 and sys.argv[4]!='K': ed=[tuple(map(int,e)) for e in sys.argv[4].split(',')]
    o=solve(W,H,n,ed,L)
    if o:
        show(o,W,H,L); print('poses',check(W,H,n,ed,o,L))
