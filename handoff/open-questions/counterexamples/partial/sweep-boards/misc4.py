import itertools,math,random,collections
import numpy as np
random.seed(3)
def expand(t):
    h=[t[0]]
    for a in t[1:]:
        while h[-1]!=a: h.append(h[-1]+(1 if a>h[-1] else -1))
    return h
def light():
    for n in(2,3,4,5):
        H=2*n+3;a=n+1;b=n+2;P=[];trough=[]
        for i in range(1,n+1):
            q=5 if i==1 else 3
            t=[0,H-i,b]
            for j in range(q): t.append(a if j%2==0 else b)
            t+=[i,H];h=expand(t);P.append(h);trough.append(max(j for j,x in enumerate(h) if x==i))
        lit=lambda s:sum(s[i]>trough[i] for i in range(n))
        start=(0,)*n;goal=tuple(len(h)-1 for h in P)
        dist={start:0};w={start:1};lay=[start];adj={}
        while lay:
            nx=[]
            for s in lay:
                A=[]
                for d in itertools.product((-1,1),repeat=n):
                    t=tuple(x+y for x,y in zip(s,d))
                    if all(0<=x<len(h) for x,h in zip(t,P)) and len({h[x] for x,h in zip(t,P)})==1: A.append(t)
                adj[s]=A
                for t in A:
                    if t not in dist: dist[t]=dist[s]+1;w[t]=0;nx.append(t)
                    if dist[t]==dist[s]+1: w[t]+=w[s]
            lay=nx
        V=len(dist);E=sum(map(len,adj.values()))//2
        T=20*3**(n-1)-2**(n+1)-1;e=(n-1)*3**(n-2)
        ok=(dist[goal]==T and w[goal]==3**e and V==2*3**n+10*4**(n-1) and E==3**(n+1)-1+7*5**(n-1))
        # fewest extinctions: 0-1.. dijkstra by extinguished count
        import heapq
        D={start:0};pq=[(0,start)]
        L=[tuple(x>t for x,t in zip(s,trough)) for s in ()]
        while pq:
            d,s=heapq.heappop(pq)
            if d>D[s]: continue
            for t in adj[s]:
                c=d+sum(s[i]>trough[i] and t[i]<=trough[i] for i in range(n))
                if c<D.get(t,1e9): D[t]=c;heapq.heappush(pq,(c,t))
        # smallest unavoidable drop: allow best-so-far minus current <= cap
        def esc(cap):
            seen={(start,0)};st=[(start,0)]
            while st:
                s,m=st.pop()
                if s==goal:return True
                for t in adj[s]:
                    l=lit(t);k=max(m,l)
                    if k-l<=cap and (t,k) not in seen: seen.add((t,k));st.append((t,k))
            return False
        print('light',n,ok,D[goal]==(3**n-1-2*n)//4,(not esc(n-2)) and esc(n-1))
def invisible():
    T=[expand([0]+list(map(int,x))+[6]) for x in('32','3251','4132')]
    def first(acc,rej):
        s=tuple(frozenset([0]) for _ in T);lay={s:('0',1)};seen={s};d=0
        while lay:
            d+=1;nx={}
            for s,(w,c) in lay.items():
                hs=int(w[-1])
                for dh in(1,-1):
                    h=hs+dh
                    if h<0 or h>6: continue
                    t=tuple(frozenset(j for i in S for j in(i-1,i+1) if 0<=j<len(P) and P[j]==h) for S,P in zip(s,T))
                    if any(not t[i] for i in acc): continue
                    if h==6:
                        if all(len(T[i])-1 in t[i] for i in acc) and all(not t[i] for i in rej): nx.setdefault('goal',['',0]);nx['goal'][1]+=c
                        continue
                    if t in seen: continue
                    nx.setdefault(t,[w+str(h),0]);nx[t][1]+=c
            if 'goal' in nx: return d,nx['goal'][1]
            seen|=set(nx);lay=nx
    print('invisible',first((0,1,2),()),first((1,2),(0,)),first((0,2),(1,)),first((0,1),(2,)))
def bay():
    bad=0
    for n in range(1,8):
        lay={(0,0,0,0):1};res=collections.defaultdict(set)
        st=[(0,0,0,0)];seen=set(st)
        while st:
            p,q,z,d=st.pop()
            if p==q==n: res[d].add(z-n);continue
            for a,b,ok in((1,0,p<n),(0,1,q<p),(1,1,q<p<n)):
                if ok:
                    t=(p+a,q+b,z+p*b-q*a,d+(a+b==2))
                    if t not in seen: seen.add(t);st.append(t)
        for d in range(0,n):
            if res[d]!=set(range(d,n*(n-1)-d*d+1,2)): bad+=1;print('BAY',n,d,res[d])
        if set(res)-set(range(max(n,1))): print('BAY extra',n)
    n=13;cur={(0,0,0):0};t=0;ans=[]
    while t<26:
        nx={}
        for (p,q,z),c in cur.items():
            for a,b,ok in((1,0,p<n),(0,1,q<p),(1,1,q<p<n),(-1,0,p-1>=q),(0,-1,q>0),(-1,-1,0<q<p)):
                if ok:
                    s=(p+a,q+b,z+p*b-q*a);k=c+abs(a)+abs(b)
                    if k<nx.get(s,999): nx[s]=k
        cur=nx;t+=1
        if (n,n,n) in cur: ans.append((t,cur[(n,n,n)]))
    print('bay bad',bad,'n=13 beats, fewest exchanges',ans)
def extract():
    def span(vs,p):
        S={(0,)*len(vs[0])} if vs else set()
        for v in vs:
            if v in S: continue
            S={tuple((x+c*y)%p for x,y in zip(s,v)) for s in S for c in range(p)}
        return S
    tot=rob=0
    for _ in range(60000):
        p=random.choice((2,3));d=random.choice((2,2,3));L=random.randint(2,7);k=random.choice((1,1,2))
        mv=[]
        pool=[]
        for _ in range(random.randint(1,4)):
            b=tuple(random.randrange(p) for _ in range(d));a=tuple(random.randrange(p) for _ in range(d))
            if random.random()<.7:
                s=sum(x*y for x,y in zip(a,b))%p
                if s: a=tuple(x*pow(s,-1,p)%p for x in a)   # projection
            pool.append((a,b))
        mv=[random.choice(pool) for _ in range(L)]
        U=[tuple(int(i==j) for j in range(d)) for i in range(d)]
        if random.random()<.4: U=U[:-1]
        zd=random.choice((0,0,1));Z=span([tuple(random.randrange(p) for _ in range(d))],p) if zd else {(0,)*d}
        def win(keep):
            for u in U:
                x=u
                for i in keep:
                    a,b=mv[i];s=sum(t*y for t,y in zip(x,b))%p;x=tuple((t-s*y)%p for t,y in zip(x,a))
                if x not in Z:return False
            return True
        tot+=1
        I=range(L)
        if not all(win([i for i in I if i not in o]) for r in range(min(k,L)+1) for o in itertools.combinations(I,r)): continue
        if k>=L: continue
        W=[m for m in range(1<<L) if win([i for i in I if m>>i&1])];M=[m for m in W if not any(x!=m and x&m==x for x in W)]
        if 0 in M: continue
        rob+=1
        def pack(u,c):
            return c==0 or any(not m&u and pack(u|m,c-1) for m in M)
        if not pack(0,k+1): print('EXTRACT',p,d,mv,U,Z,k)
    print('extraction scripts',tot,'robust nontrivial',rob)
def solid():
    c=0
    for d in(3,4,5):
        for par in(0,1):
            e=[0]*d;e[-1]=par
            def ok(s):
                return all(not(s[i] and s[(i+1)%d]) or s[(i+1)%d][1]==s[i][1]^s[i][0]^e[i] for i in range(d))
            P=[None]+[(b,z) for b in(0,1) for z in(0,1)]
            full=[s for s in itertools.product(P[1:],repeat=d) if ok(s)]
            def run(s0,K,contig):
                dist={(s0,-1):0};lay=[(s0,-1)]
                def vac(s,cr):
                    h=[i for i in range(d) if not s[i] and i!=cr]
                    if len(h)>K: return False
                    if contig and 0<len(h)<d:
                        H=set(h)
                        if sum((i-1)%d not in H for i in H)!=1: return False
                    return True
                while lay:
                    nx=[]
                    for s,cr in lay:
                        N=[]
                        for i in range(d):
                            if i==cr: continue
                            if s[i]: N.append((s[:i]+(None,)+s[i+1:],cr))
                            else:
                                for v in P[1:]:
                                    if cr>=0 and v[0]: continue
                                    t=s[:i]+(v,)+s[i+1:]
                                    if ok(t): N.append((t,cr))
                        if cr>=0:N.append((s,-1))
                        else:
                            if not any(x and x[0] for x in s):
                                N+=[(s,i) for i in range(d) if not s[i]]
                        for t in N:
                            if t not in dist and vac(*t): dist[t]=dist[(s,cr)]+1;nx.append(t)
                    lay=nx
                return dist
            for K in range(2,d+1):
                for contig in(0,1):
                    for s0 in full[:6]:
                        D=run(s0,K,contig)
                        for t in full:
                            ch=[s0[i][1]!=t[i][1] for i in range(d)];k=sum(ch)
                            if k<d:
                                if contig: continue
                                w=0 if not k else 2*(k+sum(ch[i] and not ch[i-1] for i in range(d)))
                            elif contig: w=2*d+2 if K<d else 2*d
                            else: w=2*d+2 if K==2 else 2*d
                            c+=1
                            if D.get((t,-1))!=w: print('SOLID',d,par,K,contig,s0,t,D.get((t,-1)),w)
    print('solid cases',c)
def quilt():
    def count(n,G,H,tgt,L):
        mk=lambda G:[1<<i for i in range(n)]+[1<<i|1<<j for i,j in G]
        row=[sum(1<<(i*n+j) for i in range(n) if m>>i&1 for j in range(n)) for m in range(1<<n)]
        R=mk(G);C=mk(H)
        def outer(a,b): return sum((b)<<(i*n) for i in range(n) if a>>i&1)
        cur=collections.Counter({(0,0,0):1});out={}
        # meet in the middle: state (M, a, b); M adds outer(a,b) when column sweep comes after rows
        half=[cur]
        for _ in range((L+1)//2):
            nx=collections.Counter()
            for (M,a,b),w in half[-1].items():
                for r in R: nx[(M,a^r,b)]+=w
                for c in C: nx[(M^outer(a,c),a,b^c)]+=w
            half.append(nx)
        res=[]
        for l in range(L+1):
            f=half[(l+1)//2];g=half[l//2]
            # second half: rows a', cols b', M' ; total M = M1+M2+outer(a1,b2)
            tot=0
            for (M,a,b),w in f.items():
                z=(tgt^M^outer(a,b),a,b)   # a2=a1,b2=b1
                tot+=w*g.get(z,0)
            res.append(tot)
        return res
    def ham(n,E):
        E={frozenset(x) for x in E}
        return sum(all(frozenset(p[i:i+2]) in E for i in range(n-1)) for p in itertools.permutations(range(n)))//2
    def pc(n,E):
        E={frozenset(x) for x in E}
        return min(1+sum(frozenset(p[i:i+2]) not in E for i in range(n-1)) for p in itertools.permutations(range(n)))
    c=0
    for n,N in((2,None),(3,None),(4,30)):
        al=list(itertools.combinations(range(n),2));I=sum(1<<(i*n+i) for i in range(n))
        subs=[s for r in range(len(al)+1) for s in itertools.combinations(al,r)]
        prs=list(itertools.product(subs,subs))
        if N: prs=random.sample(prs,10)+[(s,t) for s,t in random.sample([(s,t) for s in subs for t in subs if ham(n,set(s)&set(t))],8)]
        for G,H in prs:
            r=count(n,G,H,I,2*n+2);h=ham(n,set(G)&set(H));c+=1
            if r[2*n+2]!=4*(n+1)*h or any(r[:2*n+2]): print('QUILT',n,G,H,r,h)
        for G in (subs if n<4 else random.sample(subs,8)):
            p=pc(n,G)
            r=count(n,G,G,I,2*n+2*p if n<4 else min(2*n+2*p,12));c+=1
            m=next((i for i,x in enumerate(r) if x),None)
            if m!=(2*n+2*p if 2*n+2*p<len(r) else None): print('QUILT cover',n,G,p,m)
    line=[(0,1),(1,2),(2,3)]
    good=[]
    for s in itertools.permutations(range(4)):
        r=count(4,line,line,sum(1<<(i*4+s[i]) for i in range(4)),11)
        br=sum(abs(s[i]-s[i+1])!=1 for i in range(3));good.append((s,br,next((i for i,x in enumerate(r) if x),None)))
    print('quilt',c,[g for g in good if g[2] is not None]);print('one break not 11:',[g for g in good if g[1]==1 and g[2]!=11])
light();invisible();bay();extract();solid();quilt()
