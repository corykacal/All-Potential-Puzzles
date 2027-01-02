import math, itertools, numpy as np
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
        return 'mean %.3f routes %d deepest %s'%(sum(a[u]*b[u] for u in info if info[u])/b[s.s],b[s.s],max([l[2] for L in info.values() for l in L],default=0))
    def report(s):
        g,dead=s.walk(s.D); G,De=s.walk(10*s.D); W=s.W()
        print('V',len(s.V),'dead',sum(v not in s.d for v in s.V),'D',s.D,'W',round(W[s.s],4),'W0',round(s.W(0,0)[s.s],4),'bits',-math.log2(g),'luck',round(G,4),'trap',round(De,4),'C',s.counter() if s.h else None,'X',s.switches())
        print(' stages',[(a,n,round(x,4)) for a,n,x in s.stages()]); print(' false',s.false() if s.h else None)
def und(E):
    m=defaultdict(list)
    for a,b,l in E: m[a].append((b,l)); m[b].append((a,l))
    return m
if __name__=='__main__':
    h=dict(s=3,a=2,b=3,x=1,y=1,t=0)
    E=[('s','a','P'),('a','b','Q'),('b','t','P'),('a','x','P'),('x','y','P')]
    P(und(E),'s',['t'],h).report()
    m=und(E); m['x']=[('y','P')]; m['y']=[]
    P(m,'s',['t'],h).report()
    # Hanoi 3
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
    for n in (3,4):
        m=han(n); h={v:sum(x!=2 for x in v) for v in m}
        P(m,(0,)*n,[(2,)*n],h).report()
