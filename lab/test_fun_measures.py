"""Trial code for the ten numbers in measures.md. Needs Python 3 and numpy.

Run: python -B lab/test_fun_measures.py
It checks the six-state example, compares rules 3, 4, 6 and 7 with a list of
every loop-free route on random maps, and checks W by simulation.
This is a prototype: it is slow on large maps, does not merge symmetric states,
and has no simulation fallback for W.
"""
import math, itertools, random
import numpy as np
from collections import deque, defaultdict
INF=math.inf
class P:
    def __init__(s,moves,start,goals,h=None,B=25,C=0):
        # moves: dict v->list of (w,label)
        s.T=set(goals); s.s=start; s.h=h; s.mv={}; q=[start]; seen={start}
        for v in q:
            s.mv[v]=[] if v in s.T else [(w,l) for w,l in moves.get(v,[]) if w!=v]
            for w,_ in s.mv[v]:
                if w not in seen: seen.add(w); q.append(w)
        s.V=q; s.N={v:list(dict.fromkeys(w for w,_ in s.mv[v])) for v in q}
        s.e=s.bfs([start],s.N)
        R=defaultdict(list)
        for v in q:
            for w in s.N[v]: R[w].append(v)
        s.d=s.bfs([t for t in s.T if t in seen],R); s.D=s.d.get(start,INF)
        s.S={v for v in q if v in s.d and s.e[v]+s.d[v]==s.D}
        s.B=B; s.C=C
    def bfs(s,src,N,ban=None):
        d={v:0 for v in src}; q=deque(src)
        while q:
            v=q.popleft()
            for w in N.get(v,[]):
                if (v,w)!=ban and w not in d: d[w]=d[v]+1; q.append(w)
        return d
    def dd(s,v): return s.d.get(v,INF)
    def W(s,B=None,C=None):
        B=s.B if B is None else B; C=s.C if C is None else C
        L=[v for v in s.V if v in s.d and v not in s.T]; ix={v:i for i,v in enumerate(L)}
        A=np.eye(len(L)); b=np.ones(len(L))
        for v in L:
            sc={}
            for w in s.N[v]:
                if w in s.d:
                    sc[w]=s.d[v]+(B if s.d[w]<s.d[v] else 0)+(C if s.h and s.h[w]<s.h[v] else 0)
            t=sum(sc.values())
            for w,x in sc.items():
                if w in ix: A[ix[v],ix[w]]-=x/t
        x=np.linalg.solve(A,b); r={v:float(x[i]) for v,i in ix.items()}
        for t in s.T: r[t]=0.0
        return r
    def c(s,u,v):
        k=[w for w in s.N[v] if w!=u]
        return k or [w for w in s.N[v] if w==u]
    def walk(s,n):
        x={(None,s.s):1.0}; g=0; stuck=0; dead=0
        for _ in range(n):
            y=defaultdict(float)
            for (u,v),m in x.items():
                k=s.c(u,v)
                if not k: stuck+=m; continue
                for w in k:
                    if w in s.T: g+=m/len(k)
                    else: y[(v,w)]+=m/len(k)
            x=y
        dead=stuck+sum(m for (u,v),m in x.items() if v not in s.d)
        return g,dead
    def mindp(s,cost):
        best={t:0 for t in s.T}
        for v in sorted(s.S-s.T,key=s.dd):
            best[v]=min(cost(v,w)+best[w] for w in s.N[v] if s.dd(w)==s.d[v]-1)
        return best[s.s]
    def counter(s): return s.mindp(lambda v,w:int(s.h[w]>s.h[v]))
    def switches(s,g=lambda l:l):
        dq=deque([((s.s,None),0)]); done={}
        while dq:
            (v,l),c=dq.popleft()
            if (v,l) in done: continue
            done[(v,l)]=c
            if v in s.T: return c
            for w,m in s.mv[v]:
                m=g(m); k=int(l is not None and m!=l)
                (dq.append if k else dq.appendleft)(((w,m),c+k))
        return INF
    def sol(s):
        v=s.s; r=[v]
        while v not in s.T:
            v=next(w for w in s.N[v] if s.dd(w)==s.d[v]-1); r.append(v)
        return r
    def gates(s):
        r=s.sol(); return [(u,v) for u,v in zip(r,r[1:]) if not (set(s.bfs([s.s],s.N,(u,v)))&s.T)]
    def stages(s):
        g=s.gates(); W=s.W(); heads=[s.s]+[v for _,v in g]; used=set(); out=[]
        for i,x in enumerate(heads):
            nxt=g[i] if i<len(g) else None
            # BFS without nxt, without entering earlier regions
            seen={x}; q=[x]
            for v in q:
                for w in s.N[v]:
                    if (v,w)!=nxt and w not in seen and w not in used and w in s.d: seen.add(w); q.append(w)
            used|=seen; end=W[heads[i+1]] if i<len(g) else 0
            out.append((nxt,len(seen),(W[x]-end)/W[s.s]))
        return out
    def false(s):
        info={}
        for u in s.S-s.T:
            L=[]
            for v in s.N[u]:
                if v in s.S or s.dd(v)<s.d[u] or s.h[v]>s.h[u]: continue
                dist={v:1}; q=deque([v])
                while q:
                    a=q.popleft()
                    for b in s.N[a]:
                        if b not in dist and b not in s.S and s.dd(b)>=s.d[u] and s.h[b]<=s.h[a]: dist[b]=dist[a]+1; q.append(b)
                m=min(s.h[x] for x in dist)
                if m<s.h[u]:
                    x=min((dist[x],str(x)) for x in dist if s.h[x]==m); L.append((v,s.h[u]-m,x[0],s.dd(v)==INF))
            info[u]=L
        
        a=defaultdict(int); b=defaultdict(int); a[s.s]=1
        for v in sorted(s.S-s.T,key=lambda v:s.e[v]):
            for w in s.N[v]:
                if s.dd(w)==s.d[v]-1: a[w]+=a[v]
        for t in s.T: b[t]=1
        for v in sorted(s.S-s.T,key=s.dd): b[v]=sum(b[w] for w in s.N[v] if s.dd(w)==s.d[v]-1)
        return sum(a[u]*b[u] for u in info if info[u])/b[s.s],max([l[2] for L in info.values() for l in L],default=0)

def und(E):
    m=defaultdict(list)
    for a,b,l in E: m[a].append((b,l)); m[b].append((a,l))
    return m

def fresh(p,key=str):
    R=defaultdict(set)
    for v in p.V:
        for w in p.N[v]: R[w].add(v)
    cand=[v for v in p.V if v in p.d and p.d[v]>=p.D/2 and all(p.dd(w)<=p.d[v] or p.dd(w)==INF for w in set(p.N[v])|R[v])]
    cand.sort(key=lambda v:(-p.d[v],key(v)))
    def sol(v):
        r=set()
        while v not in p.T:
            w=min((w for w in p.N[v] if p.dd(w)==p.d[v]-1),key=key); r.add((v,w)); v=w
        return r
    kept=[]
    for v in cand:
        a=sol(v)
        if all(len(a&b)<len(a)/2 for b in kept): kept.append(a)
    return len(cand),len(kept)

def han(n):
    m={}
    for st in itertools.product(range(3),repeat=n):
        L=[]
        for p in range(3):
            t=[i for i in range(n) if st[i]==p]
            if t:
                i=t[0]
                for q in range(3):
                    if q!=p and all(st[j]!=q for j in range(i)): L.append((st[:i]+(q,)+st[i+1:],i))
        m[st]=L
    return m

def slide(R,C):
    m={}
    for st in itertools.permutations(range(R*C)):
        z=st.index(0);r,c=divmod(z,C);L=[]
        for dr,dc in((0,1),(1,0),(0,-1),(-1,0)):
            a,b=r+dr,c+dc
            if 0<=a<R and 0<=b<C:
                k=a*C+b;t=list(st);t[z],t[k]=t[k],t[z];L.append((tuple(t),st[k]))
        m[st]=L
    return m

def two(p,parts):
    k=len(parts);best=INF
    for A in itertools.combinations(parts,k//2): best=min(best,p.switches(lambda l:l in A))
    return best

def random_maps():
    random.seed(5)
    bad=0;n=0;nog=0
    for it in range(3000):
        N=random.randint(4,9); m=defaultdict(list)
        for a in range(N):
            for b in range(N):
                if a!=b and random.random()<0.22:
                    m[a].append((b,random.choice('PQR')))
                    if random.random()<0.6: m[b].append((a,random.choice('PQR')))
        h={v:random.randint(0,4) for v in range(N)}
        p=P(m,0,[N-1],h,C=25)
        if p.D in (0,INF): continue
        n+=1
        st=p.stages(); sh=[x for _,_,x in st]
        if abs(sum(sh)-1)>1e-9 or min(sh)<-1e-12: bad+=1; print('share',sh)
        # gates by brute force over simple paths
        paths=[]
        def go(v,path):
            if v in p.T: paths.append(path); return
            for w in p.N[v]:
                if w not in path: go(w,path+[w])
        go(0,[0])
        common=set.intersection(*[set(zip(q,q[1:])) for q in paths])
        if common!=set(p.gates()): bad+=1; print('gate')
        if p.gates()!=sorted(p.gates(),key=lambda a:p.e[a[0]]): bad+=1
        # stage order same on all simple solutions
        short=[q for q in paths if len(q)-1==p.D]
        if p.counter()!=min(sum(h[b]>h[a] for a,b in zip(q,q[1:])) for q in short): bad+=1; print('counter')
        # bits by brute force
        tot=0
        for q in short:
            pr=1/len(p.N[0])
            for u,v in zip(q,q[1:-1]): pr/=len(p.c(u,v))
            tot+=pr
        g,_=p.walk(p.D)
        if abs(g-tot)>1e-9: bad+=1; print('bits',g,tot)
    return n,bad

def aha(p):
    """Gate with the largest share among gates that show no progress, if at least 1/3."""
    k=[(x,g) for g,_,x in p.stages() if g and p.h[g[1]]>=p.h[g[0]]]
    return max(k)[1] if k and max(k)[0]>=1/3 else None

def simulate(p,C,runs):
    tot=0
    for _ in range(runs):
        v=p.s
        while v not in p.T:
            L=[w for w in p.N[v] if w in p.d]
            v=random.choices(L,[p.d[v]+25*(p.d[w]<p.d[v])+C*(p.h[w]<p.h[v]) for w in L])[0]; tot+=1
    return tot/runs

def near(a,b,e=5e-4): assert abs(a-b)<e,(a,b)

if __name__=='__main__':
    h=dict(s=3,a=2,b=3,x=1,y=1,t=0)
    E=[('s','a','P'),('a','b','Q'),('b','t','P'),('a','x','P'),('x','y','P')]
    p=P(und(E),'s',['t'],h,C=25)
    assert p.D==3; near(p.W(C=0)['s'],3.4011); near(p.W()['s'],7.5864)
    near(-math.log2(p.walk(3)[0]),1); near(p.walk(30)[0],0.998); near(p.walk(30)[1],0)
    assert p.counter()==1 and p.switches()==2 and len(p.gates())==3
    st=p.stages(); assert sum(n>1 for _,n,_ in st)==1
    for (_,_,x),y in zip(st,(.1318,.4432,.4250,0)): near(x,y)
    assert aha(p)==('a','b') and p.false()==(1,1) and fresh(p)==(2,1)
    random.seed(1); near(simulate(p,0,300000),3.4011,.03); near(simulate(p,25,300000),7.5864,.08)
    m=und(E); m['x']=[('y','P')]; m['y']=[]
    q=P(m,'s',['t'],h,C=25); near(q.walk(30)[0],.5); near(q.walk(30)[1],.5); assert aha(q) is None
    print('six-state example passes')
    n,bad=random_maps(); print(n,'random maps,',bad,'mismatches'); assert bad==0
    m=han(3); p=P(m,(0,)*3,[(2,)*3],{v:sum(x!=2 for x in v) for v in m})
    print('Hanoi, 3 discs: D',p.D,'W2a',round(p.W()[p.s],2),'bits',-math.log2(p.walk(p.D)[0]),'backward',p.counter(),'switches',p.switches(),'gates',len(p.gates()),'false',p.false(),'luck',round(p.walk(70)[0],3),'fresh',fresh(p)[1])
    m=slide(2,3); g=(1,2,3,4,5,0); e=P(m,g,[(9,)]).e; far=max(e,key=e.get)
    p=P(m,far,[g],{v:sum(v[i]!=g[i] and v[i]!=0 for i in range(6)) for v in m})
    print('2 by 3 slider, farthest start: D',p.D,'W2a',round(p.W()[far],2),'bits',-math.log2(p.walk(p.D)[0]),'backward',p.counter(),'switches',p.switches(),'two-group',two(p,[1,2,3,4,5]),'gates',len(p.gates()),'false',p.false(),'luck',round(p.walk(210)[0],3),'fresh',fresh(p)[1])
