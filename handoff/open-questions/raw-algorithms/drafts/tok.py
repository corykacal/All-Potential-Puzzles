from core import *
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
