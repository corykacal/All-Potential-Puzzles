"""Small instances of the statements in the notes on string, wire, strips, levers and folded paper
(research/motion/soft_parts.md lists the notes). Every check is a full search over a small case.
An assertion fails if a number differs from the theorem. Run: python3 -B lab/soft_parts.py"""
import itertools as it

def quotient_size(states, step, look):
    """Number of states that some play can tell apart: coarsest stable partition on the play level."""
    idx={s:i for i,s in enumerate(states)}
    # silent closure
    n=len(states); adj=[[idx[t] for t in step(s)] for s in states]; lk=[look(s) for s in states]
    comp=[-1]*n; c=0
    def closure(i):
        seen={i};q=[i]
        for x in q:
            for y in adj[x]:
                if lk[y]==lk[x] and y not in seen: seen.add(y); q.append(y)
        return seen
    cl=[closure(i) for i in range(n)]
    block=[hash(('l',lk[i])) for i in range(n)]
    cnt=len(set(block))
    while True:
        new=[]
        for i in range(n):
            quiet=frozenset(block[j] for j in cl[i])
            loud=frozenset(block[k] for j in cl[i] for y in adj[j] if lk[y]!=lk[j] for k in cl[y])
            new.append((block[i],quiet,loud))
        m={b:i for i,b in enumerate(dict.fromkeys(new))}
        block=[m[b] for b in new]
        if len(m)==cnt: return cnt
        cnt=len(m)

# 1. thread in a complete graph with d+2 places, slack included
def count(d,L): return 1+sum((d+1)*d**i for i in range(L))
for d in (1,2):
    for L in range(0,5 if d==1 else 4):
        P=range(d+2)
        walks=[()] ; level=[()]
        for _ in range(L):
            level=[w+(p,) for w in level for p in P if p!=(w[-1] if w else 0)]
            walks+=level
        W=set(walks)
        def pull(w):
            o=[0]
            for p in w:
                if len(o)>1 and o[-2]==p: o.pop()
                else: o.append(p)
            return tuple(o[1:])
        def step(w):
            full=(0,)+w
            out=[]
            if w: out.append(w[:-1])
            for p in P:
                if p!=full[-1] and w+(p,) in W: out.append(w+(p,))
            for i in range(len(full)):          # slack in and out
                for p in P:
                    if p!=full[i]:
                        v=(full[:i+1]+(p,full[i])+full[i+1:])[1:]
                        if v in W: out.append(v)
                if i+2<len(full) and full[i]==full[i+2]:
                    out.append((full[:i+1]+full[i+3:])[1:])
            return out
        look=lambda w:(w[-1] if w else 0, pull(w)==())
        print('thread d',d,'L',L,'states',len(walks),'different',quotient_size(walks,step,look),'formula',count(d,L))
        assert quotient_size(walks,step,look)==count(d,L)
        if L: assert quotient_size(walks,step,lambda w:pull(w)==())==2

# 2. thick rope past n posts
for n in (1,2,3):
    N=3*n+1
    half=lambda a,b:(a%3==0 and b in(a+1,a+2))or(a%3==1 and b==a+2)or(a%3==2 and b==a+1)
    door=lambda a,b:half(a,b)or half(b,a)
    S=[(0,)];q=[(0,)]
    for s in q:
        if len(s)<=2*n:
            for w in range(N):
                if door(s[-1],w) and w not in s: q.append(s+(w,))
    S=q; sset=set(S)
    step=lambda s:[s[:-1]]*(len(s)>1)+[s+(w,) for w in range(N) if s+(w,) in sset]
    k=quotient_size(S,step,lambda s:s[-1])
    print('posts',n,'ropes',len(S),'different',k,'ends at far place',sum(s[-1]==3*n for s in S),'bounds',2**n,5**(2*n))
    assert k==len(S)

# 3. strips: not all three alike. Least bends to show and to play, over all strips
def showable(w,play):
    sets=[p for p in it.product((0,1),repeat=3) if len(set(p))>1]
    # a bend at site 1 and at site 2 is a (pre,suf) biclique; for playing every legal move needs a common shape
    full=[p for p in it.product((0,1),repeat=3)]
    L=set(sets)
    res=[]
    for cut in (1,2):
        pre=list(it.product((0,1),repeat=cut)); suf=list(it.product((0,1),repeat=3-cut))
        bic=[(A,B) for r in range(1,len(pre)+1) for A in it.combinations(pre,r)
             for B in [tuple(b for b in suf if all(a+b in L for a in A))] if B]
        need=set()
        if play:
            for p in L:
                for i in range(3):
                    q=p[:i]+(1-p[i],)+p[i+1:]
                    if q in L: need.add(frozenset((p,q)))
        else: need={frozenset((p,)) for p in L}
        for m in range(1,6):
            ok=False
            for C in it.combinations(bic,m):
                if all(any(all(p[:cut] in A and p[cut:] in B for p in e) for A,B in C) for e in need): ok=True;break
            if ok: res.append(m);break
    return res
print('not all alike: least bends at the two inner sites, show',showable(2,False),'move',showable(2,True))

# 4. folded strips and bands
def cross(a,b,c,d):
    bt=lambda a,x,b:min(a,b)<x<max(a,b)
    return bt(a,c,b)!=bt(a,d,b)
def ok(h,edges):
    return not any(s==t and len({a,b,c,d})==4 and cross(h[a],h[b],h[c],h[d]) for (a,b,s),(c,d,t) in it.combinations(edges,2))
def alone(m,edges):
    S={h for h in it.permutations(range(m)) if ok(h,edges)}
    out=set()
    for h in S:
        at={v:i for i,v in enumerate(h)}
        for v in range(m-1):
            a,b=at[v],at[v+1];g=list(h);g[a],g[b]=v+1,v
            if tuple(g) in S: out.add((min(a,b),max(a,b)))
    return S,out
for c in range(2,7):
    S,o=alone(c+1,[(i,i+1,i%2) for i in range(c)])
    want={(0,1),(c-1,c)}|({(0,c)} if c%2==0 else set())
    dirs={tuple(h[i]<h[i+1] for i in range(c)) for h in S}
    assert o==want and len(dirs)==2**c
    print('strip',c,'creases: states',len(S),'alone',sorted(o))
for m in (4,6):
    S,o=alone(m,[(i,(i+1)%m,i%2) for i in range(m)])
    assert not o
    print('band',m,'states',len(S),'alone none')

# 5. closed rings on a bar
def bfs(T,n,s):
    d={s:0};q=[s]
    for x in q:
        for i in range(n):
            if x[:i]==T[i]:
                y=x[:i]+(1-x[i],)+x[i+1:]
                if y not in d: d[y]=d[x]+1;q.append(y)
    return d
# last k posts, by plain search
for k in (1,2,3,4):
    row=[]
    for n in range(1,13):
        T=[tuple(1 if i-k<=j<i else 0 for j in range(i)) for i in range(n)]
        row.append(bfs(T,n,(1,)*n)[(0,)*n])
    a={}
    f=lambda n:0 if n<=0 else a.setdefault(n,f(n-1)+2*f(n-k-1)+1)
    assert row==[f(n) for n in range(1,13)]
    print('rings round the last',k,'posts, moves from all on to all off:',row)
    lo,hi=1,3
    for _ in range(60):
        m=(lo+hi)/2
        if m**(k+1)-m**k-2>0: hi=m
        else: lo=m
    print('  growth',round(lo,3))
# longest threadings up to 4 rings, tree test
for n in range(1,5):
    c=t=0
    for T in it.product(*[list(it.product((0,1),repeat=i)) for i in range(n)]):
        t+=1
        m=0
        e=0
        for s in it.product((0,1),repeat=n):
            d=bfs(T,n,s); assert len(d)==2**n; m=max(m,max(d.values()))
            e+=sum(s[:i]==T[i] for i in range(n))
        assert e//2==2**n-1
        c+=m==2**n-1
    print(n,'rings:',c,'of',t,'threadings are longest')
# family tree of seven
up=[0,1,1,2,2,3,3]
T=[tuple(1 if j+1==up[i] else 0 for j in range(i)) for i in range(7)]
d=bfs(T,7,(0,)*7)
print([d[tuple(1 if j==i else 0 for j in range(7))] for i in range(7)])

# 6. strips with two long ends, and the order of plates along a chain of levers
bt=lambda a,x,b:min(a,b)<x<max(a,b)
cross=lambda a,b,c,d:bt(a,c,b)!=bt(a,d,b)
# strip with two long ends: which mountain and valley patterns fold
for c in range(1,8):
    pats=set()
    for h in it.permutations(range(c+1)):
        if any((i-j)%2==0 and cross(h[i],h[i+1],h[j],h[j+1]) for i,j in it.combinations(range(c),2)): continue
        # first square goes on beyond the border of odd creases, last beyond the border of parity c
        if any(bt(h[i],h[0],h[i+1]) for i in range(1,c,2)): continue
        if any(bt(h[i],h[c],h[i+1]) for i in range(c) if i%2==c%2): continue
        pats.add(tuple((h[i]<h[i+1])==(i%2==0) for i in range(c)))
    want={p for p in it.product((False,True),repeat=c) if abs(2*sum(p)-c)<=c%2}
    assert pats==want
    print('strip with long ends,',c,'creases:',len(pats),'patterns')
# lever count: smallest number of three-point levers. A lever gives r = a x + (1-a) y, so weights add up to one
# check the order lemma: nonzero weights with nonzero total have an order with all partial sums nonzero
for n in range(2,7):
    for w in it.product([-2,-1,1,2],repeat=n):
        if sum(w)==0: continue
        assert any(all(sum(p[:k]) for k in range(2,n+1)) for p in it.permutations(w)),w
print('order lemma ok')
