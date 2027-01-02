import itertools,math,random,collections,sys
random.seed(7)
def popc(x): return bin(x).count('1')
# ---- Long Clasp
def clasp():
    cases=0
    for m in range(1,9):
        n=2*m; w={}
        for side in(0,1):
            g=(lambda a:a-1) if side==0 else (lambda a:n-a)
            for a in range(1,m+1):
                w[('S',side,a)]=(1<<g(a),{g(x):m-a+2 for x in range(1,a+1)})
                if a>1: w[('T',side,a)]=(1<<g(a-1)|1<<g(a),{g(a):m-a+3})
        w['C']=(1<<(m-1)|1<<m,{x:1 for x in range(n)})
        names=list(w)
        if n<=10: # strict test on all functionals
            for lam in range(1,1<<n):
                pos=[v for v in names if popc(w[v][0]&lam)&1]; zer=[v for v in names if v not in set(pos)]
                mx=[max([w[u][1].get(i,0) for u in zer],default=0) for i in range(n)]
                for v in pos:
                    if not any(t>mx[i] for i,t in w[v][1].items()): print('CLASP strict',n,lam,v)
        # parity-space: choose bridges subset freely, solos forced
        T=[v for v in names if v=='C' or v[0]=='T']; S={w[v][0]:v for v in names if v!='C' and v[0]=='S'}
        best={}
        for sub in range(1<<len(T)):
            e=0;press=[]
            for i,v in enumerate(T):
                if sub>>i&1: e^=w[v][0];press.append(v)
            for q in range(1,m):
                k=m-q; tgt=(1<<(k-1))|(1<<(n-k)); r=e^tgt; P=press+[S[1<<i] for i in range(n) if r>>i&1]
                cap=[0]*n
                for v in P:
                    for i,t in w[v][1].items():
                        if t>cap[i]: cap[i]=t
                c=sum(cap); best.setdefault(q,{}).setdefault(c,[]).append(P) if c<=min(best.get(q,{9999:0})) else None
        for q in range(1,m):
            k=m-q;A=2*k*(q+2);B=2*k+q*(q+5);c=min(best[q]); cases+=1
            if c!=min(A,B): print('CLASP price',n,q,c,A,B)
            if B<A and min(len(p) for p in best[q][c])!=2*q+1: print('CLASP presses',n,q)
    print('clasp cases',cases)
# ---- spine lengths by own search over sets of walks
def spine(q,adj,k):
    # state h[v]= largest j s.t. all walks with <=j vertices ending at v embed
    pred=[[u for u in range(q) if v in adj[u]] for v in range(q)]
    st=(0,)*q; seen={st}; lay=[st]; d=0
    while lay:
        nx=[]
        for s in lay:
            if min(s)==k: return d
            for v in range(q):
                h=min([k]+[s[u]+1 for u in pred[v]])
                if h>s[v]:
                    t=s[:v]+(h,)+s[v+1:]
                    if t not in seen: seen.add(t);nx.append(t)
        lay=nx;d+=1
def embeds_all(word,q,adj,k):
    def go(pos,last,n):
        if n==k: return True
        for v in (range(q) if last is None else adj[last]):
            p=pos
            while p<len(word) and word[p]!=v:p+=1
            if p==len(word): return False
            if not go(p+1,v,n+1): return False
        return True
    return go(0,None,0)
def spines():
    c=0
    for q in range(2,6):
        adj=[set(range(q))-{i} for i in range(q)]
        for k in range(1,7 if q<5 else 5):
            c+=1
            if spine(q,adj,k)!=q+(k-1)*(q-1): print('SPINE complete',q,k)
    for a in range(1,4):
        for b in range(a,5 if a<3 else 4):
            q=a+b; adj=[set(range(a,q)) if i<a else set(range(a)) for i in range(q)]
            for k in range(1,7):
                h=k//2;c+=1
                w=h*q+a if k%2==0 else (h+1)*q
                if spine(q,adj,k)!=w: print('SPINE bip',a,b,k,spine(q,adj,k),w)
    for _ in range(300):
        q=random.randint(2,4);adj=[{v for v in range(q) if v!=u and random.random()<.5} for u in range(q)];k=random.randint(1,4)
        tau=min(len(F) for r in range(q+1) for F in itertools.combinations(range(q),r) if acyc(q,adj,F))
        L=spine(q,adj,k);c+=1
        if not q+(k-1)*tau<=L<=k*q or(k==2 and L!=q+tau): print('SPINE bound',q,adj,k,L,tau)
        # brute confirm no shorter word when small
        if L<=6:
            if any(embeds_all(w,q,adj,k) for w in itertools.product(range(q),repeat=L-1)) or not any(embeds_all(w,q,adj,k) for w in itertools.product(range(q),repeat=L)): print('SPINE brute',q,adj,k,L)
    print('spine cases',c)
def acyc(q,adj,F):
    R=set(range(q))-set(F)
    while R:
        s=[v for v in R if not any(v in adj[u] for u in R)]
        if not s:return False
        R-=set(s)
    return True
# ---- necklace theorem
def weave():
    def ns(M,X):
        rows=[sum(M[i][j]<<k for k,j in enumerate(X)) for i in X]
        r=0
        for b in range(len(X)):
            p=next((i for i in range(r,len(rows)) if rows[i]>>b&1),None)
            if p is None:return False
            rows[r],rows[p]=rows[p],rows[r]
            for i in range(len(rows)):
                if i!=r and rows[i]>>b&1: rows[i]^=rows[r]
            r+=1
        return True
    c=0
    for n,N in((5,250),(6,120),(7,40)):
        for _ in range(N):
            M=[[0]*n for _ in range(n)];pr=random.choice((.3,.5,.7));pd=random.choice((.15,.3,.5))
            for i in range(n):
                M[i][i]=int(random.random()<pd)
                for j in range(i): M[i][j]=M[j][i]=int(random.random()<pr)
            legal=[ns(M,[i for i in range(n) if s>>i&1]) for s in range(1<<n)]
            dist={0:0};lay=[0]
            while lay:
                nx=[]
                for s in lay:
                    for i in range(n):
                        t=s^(1<<i)
                        if legal[t] and t not in dist: dist[t]=dist[s]+1;nx.append(t)
                lay=nx
            good=[]
            for s in range(1<<n):
                U={i for i in range(n) if s>>i&1};ok=True
                while U:
                    C={U.pop()};st=list(C)
                    while st:
                        x=st.pop()
                        for y in list(U):
                            if M[x][y]: U.discard(y);C.add(y);st.append(y)
                    if not any(M[x][x] for x in C): ok=False
                good.append(ok)
            for X in range(1<<n):
                w=None
                if legal[X]:
                    z=[popc(X)+2*popc(U^X) for U in range(1<<n) if U&X==X and good[U]]
                    w=min(z) if z else None
                c+=1
                if dist.get(X)!=w: print('WEAVE',n,M,X,dist.get(X),w)
    print('weave targets',c)
# ---- Counterweight schedules
def clip():
    c=0
    for p in range(1,14):
        for q in range(1,14):
            g=math.gcd(p,q);n=p+q
            def run(cap):
                lay={0:{}};lay=collections.Counter()
                import heapq
                # cost d+2 per lap; dijkstra with counts, return to 0
                D={};W=collections.Counter();pq=[];
                def push(c0,v,w):
                    if v not in D or c0<D[v]: D[v]=c0;W[v]=w;heapq.heappush(pq,(c0,v))
                    elif c0==D[v]: W[v]+=w
                if p<=cap: push(p+2,p,1)
                done=set()
                while pq:
                    d,v=heapq.heappop(pq)
                    if v in done or D[v]!=d: continue
                    done.add(v)
                    if v==0: return d+2,W[0]
                    for t,l in((v+p,p),(v-q,q)):
                        if 0<=t<=cap: push(d+l+2,t,W[v])
                return None
            P,Q=p//g,q//g;want=2+2*(p*q+n)//g;c+=1
            if run(n-g-1) is not None: print('CLIP feasible below',p,q)
            for cap in range(n-g,n):
                if run(cap)!=(want,1): print('CLIP',p,q,cap,run(cap),want)
            for k in range(1,min(P,Q)+1):
                if run((P+Q-1+k)*g)!=(want,2**(k-1)): print('CLIP k',p,q,k,run((P+Q-1+k)*g),want)
    print('clip pairs',c)
clip();spines();weave();clasp()
