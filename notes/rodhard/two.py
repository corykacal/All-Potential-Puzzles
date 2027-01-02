# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# each plate read by at most two rods: compare the rule with a full search
import random,sys
from collections import deque
def comps(N,rules):
    need=[]
    for c in rules:
        f=sum(1<<i for i,b in c if b); n=sum(1<<i for i,b in c if not b); need.append((f,n))
    full=(1<<N)-1
    ok=[all((s&f) or ((~s)&full&n) for f,n in need) for s in range(1<<N)]
    lab=[-1]*(1<<N); k=0
    for s in range(1<<N):
        if ok[s] and lab[s]<0:
            lab[s]=k; q=[s]
            while q:
                u=q.pop()
                for i in range(N):
                    v=u^(1<<i)
                    if ok[v] and lab[v]<0: lab[v]=k; q.append(v)
            k+=1
    return ok,lab
def dist(N,ok,s):
    d={s:0}; q=deque([s])
    while q:
        u=q.popleft()
        for i in range(N):
            v=u^(1<<i)
            if ok[v] and v not in d: d[v]=d[u]+1; q.append(v)
    return d
def pieces(N,rules):
    """list of (rods, lines, has free rod); lines are plates"""
    live=[c for c in rules if not any((i,not b) in c for i,b in c)]
    who=[[] for _ in range(N)]
    for r,c in enumerate(live):
        for i,b in c: who[i].append((r,b))
    line=[len(w)==2 and w[0][1]!=w[1][1] for w in who]
    par=list(range(len(live)))
    def find(x):
        while par[x]!=x: x=par[x]
        return x
    for i in range(N):
        if line[i]: par[find(who[i][0][0])]=find(who[i][1][0])
    out={}
    for r,c in enumerate(live):
        o=out.setdefault(find(r),[0,0,False]); o[0]+=1
        if any(not line[i] for i,b in c): o[2]=True
    P={k:[v[0],[],v[2]] for k,v in out.items()}
    for i in range(N):
        if line[i]: P[find(who[i][0][0])][1].append(i)
    return list(P.values())
def rand_inst(N):
    slots=[i for i in range(N) for _ in range(2)]; random.shuffle(slots)
    slots=slots[:random.randint(0,2*N)]; rules=[]
    while slots:
        k=random.choice((1,2,2,3,3,3)); c=[]
        for _ in range(min(k,len(slots))):
            c.append((slots.pop(),random.random()<.5))
        rules.append(sorted(set(c)))
    # make opposite wishes likely
    if random.random()<.7:
        seen={}
        R=[]
        for c in rules:
            d=[]
            for i,b in c:
                if i in seen: b=not seen[i]
                else: seen[i]=b
                d.append((i,b))
            R.append(sorted(set(d)))
        rules=R
    return rules
random.seed(5); n=0; kinds={}; worst={}
for _ in range(int(sys.argv[1])):
    N=random.randint(1,7); rules=rand_inst(N)
    ok,lab=comps(N,rules); P=pieces(N,rules)
    none=any(len(l)<r and not f for r,l,f in P)
    assert none==(not any(ok)),(N,rules)
    if none: kinds['none']=kinds.get('none',0)+1; continue
    frozen=0
    for r,l,f in P:
        if not f and len(l)==r:
            for i in l: frozen|=1<<i
    good=[s for s in range(1<<N) if ok[s]]
    key={}
    for s in good:
        assert key.setdefault(s&frozen,lab[s])==lab[s],(N,rules)
    assert len(set(key.values()))==len(key)
    cyc=sum(1 for r,l,f in P if not f and len(l)==r)
    assert len(key)==2**cyc
    kinds[cyc]=kinds.get(cyc,0)+1
    s=random.choice(good); d=max(dist(N,ok,s).values()); n+=1
    worst[N]=max(worst.get(N,0),d)
print(n,kinds,worst)
