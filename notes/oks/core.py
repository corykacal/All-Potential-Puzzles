# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""SAT search for machines with one loose key. Plates have axis a in 0..2 and stroke s = +1 or -1."""
import itertools, sys, time
from pysat.solvers import Solver
def bits(n): return list(itertools.product((0,1), repeat=n))
def closure2(R, n):
    """all positions that agree with R on every pair of plates"""
    R=set(R); P={}
    for i in range(n):
        for j in range(i,n): P[i,j]={(x[i],x[j]) for x in R}
    return [x for x in bits(n) if all((x[i],x[j]) in P[i,j] for i in range(n) for j in range(i,n))]
def flip(x,i): return x[:i]+(1-x[i],)+x[i+1:]
def find(R, n, axis, stroke, box, T=None, together=False, minimal=False, limit=None, solver='cadical195', stats=None):
    R=[tuple(x) for x in R]; RS=set(R); hat=closure2(R,n)
    cells=list(itertools.product(*[range(b) for b in box])); CS=set(cells)
    if T is None: T=sum(box)+2
    cnt=[0]; clauses=[]
    def new(): cnt[0]+=1; return cnt[0]
    def add(c): clauses.append(c)
    d=[tuple((stroke[i] if a==axis[i] else 0) for a in range(3)) for i in range(n)]
    def plus(h,v,t=1): return (h[0]+t*v[0],h[1]+t*v[1],h[2]+t*v[2])
    A={h:new() for h in cells}
    F=[{} for _ in range(n)]
    def f(i,g):
        if g not in F[i]: F[i][g]=new()
        return F[i][g]
    def need(x,h): return [A[h]]+[f(i,plus(h,d[i],-x[i])) for i in range(n)]
    for x in hat:
        if x not in RS:
            for h in cells: add([-v for v in need(x,h)])
    L={}
    for x in R:
        for h in cells:
            v=new(); L[x,h]=v; q=need(x,h)
            for w in q: add([-v,w])
            add([v]+[-w for w in q])
    units=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    for x in R:
        root={h:new() for h in cells}
        add(list(root.values()))
        # at most one root (sequential)
        prev=None
        for h in cells:
            s=new(); add([-root[h],s])
            if prev is not None: add([-prev,s]); add([-prev,-root[h]])
            prev=s
        for h in cells: add([-root[h],L[x,h]])
        reach=root
        for t in range(T):
            nxt={h:new() for h in cells}
            for h in cells:
                add([-nxt[h],L[x,h]])
                add([-nxt[h],reach[h]]+[reach[g] for u in units for g in [plus(h,u)] if g in CS])
            reach=nxt
        for h in cells: add([-L[x,h],reach[h]])
    for x in R:
        for i in range(n):
            y=flip(x,i)
            if x[i]==0 and y in RS:
                ors=[]
                for h in cells:
                    e=new(); add([-e,L[x,h]]); add([-e,L[y,h]]); ors.append(e)
                    if together:
                        g=plus(h,d[i])
                        if g in CS:
                            e=new(); add([-e,L[x,h]]); add([-e,L[y,g]]); ors.append(e)
                add(ors)
    if together:
        for y in R:
            for z in R:
                D=[i for i in range(n) if y[i]!=z[i]]
                if len(D)<2: continue
                if len({axis[i] for i in D})>1: continue
                ts={(z[i]-y[i])*stroke[i] for i in D}
                if len(ts)>1: continue
                # geodesic route inside R?
                front={y}
                for _ in D:
                    front={flip(w,i) for w in front for i in D if w[i]==y[i] and flip(w,i) in RS}
                if z in front: continue
                t=ts.pop(); a=axis[D[0]]; u=tuple(t if b==a else 0 for b in range(3))
                for h in cells:
                    add([-L[y,h],-L[z,h]])
                    g=plus(h,u)
                    if g in CS: add([-L[y,h],-L[z,g]])
    s=Solver(name=solver, bootstrap_with=clauses)
    def extract():
        m=s.get_model(); M=set(v for v in m if v>0)
        return dict(A=[h for h in cells if A[h] in M], F=[sorted(g for g,v in F[i].items() if v in M) for i in range(n)],
            L={h:[x for x in R if L[x,h] in M] for h in cells if A[h] in M})
    ok=s.solve()
    if stats is not None: stats.update(vars=cnt[0], clauses=len(clauses))
    if not ok: s.delete(); return None
    sol=extract()
    s.delete()
    return sol
def check(R,n,axis,stroke,sol,together=False):
    """independent check by playing all arrangements"""
    RS=set(R); A=set(sol['A']); F=[set(f) for f in sol['F']]
    d=[tuple((stroke[i] if a==axis[i] else 0) for a in range(3)) for i in range(n)]
    hat=closure2(R,n)
    def legal(x,h): return h in A and all((h[0]-x[i]*d[i][0],h[1]-x[i]*d[i][1],h[2]-x[i]*d[i][2]) in F[i] for i in range(n))
    K={x:[h for h in A if legal(x,h)] for x in hat}
    for x in hat:
        if x not in RS:
            if K[x]: return 'illegal position '+str(x)
            continue
        if not K[x]: return 'missing '+str(x)
        S=set(K[x]); st=[K[x][0]]; seen={K[x][0]}
        while st:
            h=st.pop()
            for u in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]:
                g=(h[0]+u[0],h[1]+u[1],h[2]+u[2])
                if g in S and g not in seen: seen.add(g); st.append(g)
        if len(seen)!=len(S): return 'not joined '+str(x)
    for x in R:
        for i in range(n):
            y=flip(x,i)
            if x[i]==0 and y in RS:
                good=bool(set(K[x])&set(K[y]))
                if not good and together:
                    good=any((h[0]+d[i][0],h[1]+d[i][1],h[2]+d[i][2]) in set(K[y]) for h in K[x])
                if not good: return 'move lost '+str(x)+str(y)
    return 'ok'
def show(n,axis,stroke,sol):
    out=[]
    for h in sol['A']:
        xs=sol['L'][h]
        if xs:
            S=''.join('OIF'[2 if len({x[i] for x in xs})==2 else xs[0][i]] for i in range(n))
            out.append((h,S,len(xs)))
    return out
