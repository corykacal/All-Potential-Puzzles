# search: E in the d-cube (NPC), contractible locally convex connected subsets QH,QK,
# two components of the intersection whose relative element is a proper power
import sys, itertools, random, time
from spec import npc
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==-x: o.pop()
        else: o.append(x)
    return tuple(o)
def inv(w): return tuple(-x for x in reversed(w))
def mul(a,b): return red(a+b)
def root_exp(w):
    w=list(red(w))
    while len(w)>1 and w[0]==-w[-1]: w=w[1:-1]
    L=len(w)
    if L==0: return 0
    for p in range(1,L+1):
        if L%p==0 and w[:p]*(L//p)==w: return L//p
def component(d,R,v0):
    S={v0}; st=[v0]
    while st:
        a=st.pop()
        for i in range(d):
            b=a^(1<<i)
            if b in R and b not in S: S.add(b); st.append(b)
    return S
def pi1(d,E):
    """edge words in a free group, or None if relators remain"""
    E=set(E); v0=min(E); par={v0:None}; st=[v0]; word={}; gid=0
    order=[v0]
    while st:
        a=st.pop(0)
        for i in range(d):
            b=a^(1<<i)
            if b in E and b not in par: par[b]=a; st.append(b); word[(a,b)]=(); word[(b,a)]=()
    for a in E:
        for i in range(d):
            b=a^(1<<i)
            if b in E and a<b and (a,b) not in word:
                gid+=1; word[(a,b)]=(gid,); word[(b,a)]=(-gid,)
    rel=[]
    for a in E:
        for i in range(d):
            for j in range(i+1,d):
                p,q=1<<i,1<<j
                if a&p or a&q: continue
                if a|p in E and a|q in E and a|p|q in E:
                    rel.append(red(word[(a,a|p)]+word[(a|p,a|p|q)]+word[(a|p|q,a|q)]+word[(a|q,a)]))
    sub={}
    def app(w):
        o=()
        for x in w:
            y=sub.get(abs(x))
            o+= (x,) if y is None else (y if x>0 else inv(y))
        return red(o)
    rel=[r for r in rel if r]
    while rel:
        rel=[r for r in rel if r]
        if not rel: break
        rel.sort(key=len)
        done=False
        for r in rel:
            for k,x in enumerate(r):
                if sum(1 for y in r if abs(y)==abs(x))==1:
                    # x = inverse of rest
                    rest=r[k+1:]+r[:k]   # x*rest=1 (cyclic)
                    val=inv(rest) if x>0 else rest
                    g=abs(x)
                    for h in list(sub):
                        sub[h]=red(tuple(itertools.chain.from_iterable((val if y==g else inv(val) if y==-g else (y,)) for y in sub[h])))
                    sub[g]=red(val)
                    rel=[red(tuple(itertools.chain.from_iterable((val if y==g else inv(val) if y==-g else (y,)) for y in s))) for s in rel]
                    done=True; break
            if done: break
        if not done: return None
    w2={e:app(w) for e,w in word.items()}
    return w2
def convex_sets(d,E,limit=200000):
    E=frozenset(E); seen=set(); st=[]
    def close(S):
        S=set(S); q=list(S)
        while q:
            v=q.pop()
            nb=[1<<i for i in range(d) if v^(1<<i) in S]
            for a,b in itertools.combinations(nb,2):
                x=v^a^b
                if x in E and x not in S: S.add(x); q.append(x); q.extend(x^(1<<i) for i in range(d) if x^(1<<i) in S)
        return frozenset(S)
    for v in E:
        s=frozenset([v]); seen.add(s); st.append(s)
    while st and len(seen)<limit:
        s=st.pop()
        for v in s:
            for i in range(d):
                u=v^(1<<i)
                if u in E and u not in s:
                    t=close(s|{u})
                    if t not in seen: seen.add(t); st.append(t)
    return seen
def potential(d,Q,word):
    q0=min(Q); phi={q0:()}; st=[q0]
    while st:
        a=st.pop()
        for i in range(d):
            b=a^(1<<i)
            if b in Q:
                w=mul(phi[a],word[(a,b)])
                if b not in phi: phi[b]=w; st.append(b)
                elif phi[b]!=w: return None
    return phi
def comps(d,S):
    S=set(S); out=[]
    while S:
        v=next(iter(S)); c=component(d,S,v); out.append(c); S-=c
    return out
def search(d,E,first=True,limit=200000):
    word=pi1(d,E)
    if word is None: return 'notfree'
    if all(w==() for w in word.values()): return None
    Qs=[(Q,potential(d,Q,word)) for Q in convex_sets(d,E,limit)]
    Qs=[(Q,p) for Q,p in Qs if p is not None]
    # keep maximal ones first is enough? use all
    best=None
    Qs.sort(key=lambda t:-len(t[0]))
    M=[]
    for Q,p in Qs:
        if not any(Q<Q2 for Q2,_ in M): M.append((Q,p))
    for (A,pa),(B,pb) in itertools.combinations_with_replacement(M,2):
        I=A&B
        if not I or I==A or I==B: continue
        cs=comps(d,I)
        if len(cs)<2: continue
        g=[mul(pa[min(c)],inv(pb[min(c)])) for c in cs]
        for x,y in itertools.combinations(range(len(cs)),2):
            e=root_exp(mul(g[y],inv(g[x])))
            if e and e>=2:
                return (sorted(E),sorted(A),sorted(B),[sorted(c) for c in cs],g,e)
    return ('none',len(Qs),len(M))
if __name__=='__main__':
    d=int(sys.argv[1]); N=1<<d
    if d<=4:
        seen=bytearray(1<<N); perms=[]
        for p in itertools.permutations(range(d)):
            for f in range(N):
                m=[0]*N
                for v in range(N):
                    u=0
                    for i in range(d):
                        if v>>i&1: u|=1<<p[i]
                    m[v]=u^f
                perms.append(m)
        k=0; t=time.time(); res={}
        for code in range(1,1<<N):
            if seen[code]: continue
            R=[v for v in range(N) if code>>v&1]
            for m in perms:
                c=0
                for v in R: c|=1<<m[v]
                seen[c]=1
            if not npc(d,R): continue
            if len(component(d,set(R),R[0]))<len(R): continue
            r=search(d,R)
            if r is None: continue
            k+=1
            if r=='notfree': print('notfree',R); continue
            if r[0]!='none': print('FOUND',r,flush=True)
            else: res[len(R)]=max(res.get(len(R),(0,0)),r[1:])
        print('connected NPC with loops',k,res,round(time.time()-t,1))
