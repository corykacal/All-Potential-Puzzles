"""Split a puzzle into its prime parts under fair equality.

Two puzzles are fairly equal when a matching of positions answers every move by exactly one
move and solved positions meet solved positions only. A pile of puzzles is moved one part at
a time and is solved when all parts are solved at once. `factors` lists the prime parts of a
puzzle. It needs that from every position a solved one can be reached, and a position without
an idle move (a move to a fairly equal position). It returns None when that fails. The method
and its proof are in research/universal/kept_features.md.

Run `python -B lab/kept_features.py` for a table of classic puzzles.
"""
from collections import defaultdict

# a puzzle: (succ: tuple of frozenset, goal: tuple of 0/1, start)
def reach(succ, s):
    seen={s}; st=[s]
    while st:
        v=st.pop()
        for w in succ[v]:
            if w not in seen: seen.add(w); st.append(w)
    return seen
def refine(succ, goal, nodes):
    nodes=list(nodes)
    col={v:int(goal[v]) for v in nodes}; k=len(set(col.values()))
    ren={c:i for i,c in enumerate(sorted(set(col.values())))}
    # keep goal value inside key for canonical order
    key={v:(col[v],) for v in nodes}
    srt=sorted(set(key.values())); m={x:i for i,x in enumerate(srt)}; col={v:m[key[v]] for v in nodes}
    while True:
        key={v:(col[v],tuple(sorted({col[w] for w in succ[v]}))) for v in nodes}
        srt=sorted(set(key.values()))
        m={x:i for i,x in enumerate(srt)}
        col={v:m[key[v]] for v in nodes}
        if len(srt)==k: return col,k
        k=len(srt)
def canon(succ, goal, start):
    nodes=reach(succ,start)
    col,k=refine(succ,goal,nodes)
    s2=[None]*k; g2=[None]*k
    for v in nodes:
        c=col[v]
        if s2[c] is None:
            s2[c]=tuple(sorted({col[w] for w in succ[v]})); g2[c]=int(goal[v])
    return (tuple(s2),tuple(g2),col[start])
def product(a,b):
    sa,ga,ra=a; sb,gb,rb=b; m=len(sb)
    succ=[]; goal=[]
    for i in range(len(sa)):
        for j in range(m):
            succ.append([x*m+j for x in sa[i]]+[i*m+y for y in sb[j]])
            goal.append(ga[i]&gb[j])
    return canon(succ,goal,ra*m+rb)
UNIT=(((),),(1,),0)
def dist(a):
    s,g,r=a; d=0; F={r}; seen={r}
    while F:
        if any(g[v] for v in F): return d
        F={w for v in F for w in s[v]}-seen; seen|=F; d+=1
    return None


def maps(t):
    """additive readings of the minimal form t; None when a hypothesis fails"""
    s,g,r=t; n=len(s)
    def far(T):
        d={v:0 for v in T}; F=list(T); pred=[[] for _ in range(n)]
        for v in range(n):
            for w in s[v]: pred[w].append(v)
        while F:
            G=[]
            for v in F:
                for u in pred[v]:
                    if u not in d: d[u]=d[v]+1; G.append(u)
            F=G
        return tuple(d[v] for v in range(n)) if len(d)==n else None
    norm=far([v for v in range(n) if g[v]])
    if norm is None: return None
    phi=[norm]; seen={norm}
    while True:
        cls={}; zero=set()
        for v in range(n):
            for w in s[v]:
                e=tuple(f[w]-f[v] for f in phi)
                if any(e): cls.setdefault(e,{}).setdefault(v,[]).append(w)
                else: zero.add(v)
        run={}
        for e,m in cls.items():
            memo={}
            def L(v):
                if v not in memo: memo[v]=1+max(L(w) for w in m[v]) if v in m else 0
                return memo[v]
            run[e]=tuple(L(v) for v in range(n))
        new=[f for f in dict.fromkeys(run.values()) if f not in seen]
        if not new:
            calm=far([v for v in range(n) if v not in zero])
            if calm is None: return None
            if calm in seen or not any(calm): return phi,cls,run,norm,calm
            new=[calm]
        phi+=new; seen|=set(new)
def factors(t):
    """prime factors of the fair type t as a sorted list of fair types"""
    if t==UNIT: return []
    m=maps(t)
    if m is None: return None
    phi,cls,run,norm,calm=m; s,g,r=t
    places=list(dict.fromkeys(run.values())); pi={f:i for i,f in enumerate(places)}
    rule={}
    for e,mm in cls.items():
        v=next(iter(mm)); w=mm[v][0]; p=pi[run[e]]
        d=tuple(f[w]-f[v] for f in places)
        assert d[p]==-1 and all(x>=0 for i,x in enumerate(d) if i!=p)
        make=tuple(x+(1 if i==p else 0) for i,x in enumerate(d))
        rule.setdefault(p,[]).append((make,norm[w]-norm[v],calm[w]-calm[v]))
    def one(p):
        k=len(places); st=tuple(1 if i==p else 0 for i in range(k))
        ids={st:0}; order=[st]; succ=[]; goal=[]
        for m0 in order:
            nx=[]
            for q in range(k):
                if m0[q]:
                    for make,dn,dc in rule[q]:
                        y=tuple(m0[i]-(i==q)+make[i] for i in range(k))
                        if y not in ids: ids[y]=len(order); order.append(y)
                        nx.append(ids[y])
                    if any(dc<0 for _,_,dc in rule[q]): nx.append(ids[m0])
            succ.append(nx); goal.append(all(all(dn>=0 for _,dn,_ in rule[q]) for q in range(k) if m0[q]))
        return canon(succ,goal,0)
    out=[]
    for p,f in enumerate(places): out+= [one(p)]*f[r] if f[r] else []
    return sorted(out)
def prod_all(fs):
    x=UNIT
    for f in fs: x=product(x,f)
    return x


def build(start,moves,goal):
    ids={start:0}; order=[start]; succ=[]
    for p in order:
        r=[]
        for q in moves(p):
            if q not in ids: ids[q]=len(order); order.append(q)
            r.append(ids[q])
        succ.append(r)
    return canon(succ,[int(goal(p)) for p in order],0),len(order)
def rings(n):
    def mv(p):
        yield (1-p[0],)+p[1:]
        for i in range(1,n):
            if p[i-1] and not any(p[:i-1]): yield p[:i]+(1-p[i],)+p[i+1:]
    return build((1,)*n,mv,lambda p:not any(p))
def hanoi(n,ok=lambda a,b:True,pegs=3):
    def mv(p):
        for i in range(n):
            if p[i] in p[:i]: continue
            for b in range(pegs):
                if b!=p[i] and b not in p[:i] and ok(p[i],b): yield p[:i]+(b,)+p[i+1:]
    return build((0,)*n,mv,lambda p:all(x==pegs-1 for x in p))
def slide(r,c,start=None):
    N=r*c; G=tuple(range(1,N))+(0,)
    def mv(p):
        z=p.index(0); y,x=divmod(z,c)
        for dy,dx in((0,1),(1,0),(0,-1),(-1,0)):
            a,b=y+dy,x+dx
            if 0<=a<r and 0<=b<c:
                q=list(p); q[z],q[a*c+b]=q[a*c+b],0; yield tuple(q)
    # a farthest start
    s=G; seen={G}; F=[G]
    while F: s=F[-1]; F=[q for p in F for q in mv(p) if q not in seen and not seen.add(q)]
    return build(s,mv,lambda p:p==G)
def river():
    def safe(s): return not((s[1]==s[2]!=s[0]) or (s[2]==s[3]!=s[0]))
    def mv(s):
        for i in range(4):
            if s[i]==s[0]:
                t=list(s); t[0]=1-s[0]
                if i: t[i]=1-s[i]
                if safe(t): yield tuple(t)
    return build((0,)*4,mv,lambda s:all(s))


def table():
    for name, x in ([(f"Chinese rings, {n} rings", rings(n)) for n in range(1, 8)]
                    + [(f"Tower of Hanoi, {n} discs", hanoi(n)) for n in range(1, 6)]
                    + [(f"Hanoi, neighbouring pegs only, {n} discs", hanoi(n, lambda a, b: abs(a-b) == 1)) for n in range(1, 5)]
                    + [(f"Hanoi, one-way round, {n} discs", hanoi(n, lambda a, b: (b-a) % 3 == 1)) for n in range(1, 5)]
                    + [(f"Hanoi, four pegs, {n} discs", hanoi(n, pegs=4)) for n in range(1, 4)]
                    + [("sliding squares 2 by 2", slide(2, 2)), ("sliding squares 2 by 3", slide(2, 3)),
                       ("wolf, goat and cabbage", river())]):
        t, N = x
        f = factors(t)
        print(f"{name}: {N} positions, fair form {len(t[0])}, length {dist(t)}, {len(f)} prime parts, longest {max(dist(q) for q in f)}")


if __name__ == "__main__":
    table()
