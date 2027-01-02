import itertools,math,random,collections
from fractions import Fraction as Fr
random.seed(5)
def switch(n,d,h,clicks=(1,-1),wings=(1,-1)):
    full=(1<<n)-1; home=1
    lev={}
    for p in range(n): lev[(p,(full,)*h)]=1
    seen=set(lev); t=0; goal=(0,(home,)*h)
    while lev:
        if goal in lev: return t,lev[goal]
        nx=collections.Counter()
        for (p,S),w in lev.items():
            for c in clicks: nx[((p+c)%n,S)]+=w
            for s in wings:
                q=(p+s*d)%n; T=[]
                for j in range(h):
                    x=S[j]
                    if x>>p&1: x=(x&~(1<<p))|(1<<q)
                    if j: x|=S[j-1]
                    T.append(x)
                nx[(p,tuple(T))]+=w
        lev={k:v for k,v in nx.items() if k not in seen}; seen|=set(lev); t+=1
    return None
def test_switch():
    N=0
    for h,mx in((1,9),(2,7),(3,5)):
        for n in range(3,mx+1):
            for d in range(1,(n+1)//2):
                if 2*d>=n: continue
                g=math.gcd(n,d); T=h*(n-1)
                for cl,wi,want in(((1,-1),(1,-1),(d*(n-d)+T,2**(h+1))),((1,),(1,-1),(d*(n-d)+T,2**h)),((1,),(1,),(d*(n-1)+T,1)),((1,),(-1,),((n-d)*(n-1)+T,1))):
                    r=switch(n,d,h,cl,wi); N+=1
                    if g>1: want=None
                    if r!=want: print('SWITCH',n,d,h,cl,wi,r,want)
    print('switch cases',N)
def bells(n,h):
    idx=lambda r,c:r*n+c%n
    N=n*h+1; A=[set() for _ in range(N)]
    def e(a,b): A[a].add(b);A[b].add(a)
    for c in range(n):
        e(idx(0,c),idx(0,c+1))
        for r in range(1,h): e(idx(r,c),idx(r-1,c-1)); e(idx(r,c),idx(r-1,c+1))
        e(idx(h-1,c),N-1)
    return N,A
def play(N,A,score,r,early,cap):
    # returns (min cost, count)
    best=None
    for s in range(N):
        cur={s:{0:1}}
        for L in range(r):
            for k in score:
                if early:
                    layer=cur; acc={v:dict(x) for v,x in cur.items()}
                    while layer:
                        nl={}
                        for v,x in layer.items():
                            for c,w in x.items():
                                if c>=cap: continue
                                for u in A[v]:
                                    nl.setdefault(u,{}); nl[u][c+1]=nl[u].get(c+1,0)+w
                        for v,x in nl.items():
                            y=acc.setdefault(v,{})
                            for c,w in x.items(): y[c]=y.get(c,0)+w
                        layer=nl
                    acc.pop(k,None); cur=acc
                elif k in cur:
                    x=cur.pop(k)
                    for c,w in x.items():
                        if c>=cap: continue
                        for u in A[k]:
                            y=cur.setdefault(u,{}); y[c+1]=y.get(c+1,0)+w
        for c,w in cur.get(s,{}).items():
            if best is None or c<best[0]: best=(c,w)
            elif c==best[0]: best=(c,best[1]+w)
    return best
def squares(N,A):
    S=set()
    for a in range(N):
        for b in A[a]:
            for c in A[b]:
                if c==a: continue
                for d in A[c]&A[a]:
                    if d!=b: S.add(min(((a,b,c,d),(b,c,d,a),(c,d,a,b),(d,a,b,c),(d,c,b,a),(c,b,a,d),(b,a,d,c),(a,d,c,b))))
    return S
def test_bells():
    tot=0
    for n,h in((5,2),(7,2),(5,3),(9,2),(7,3)):
        N,A=bells(n,h); S=squares(N,A); assert len(S)==n*h,(n,h,len(S))
        cols=list(range(0,n-1,2))+list(range(1,n-1,2))+[n-1]
        # columns 0,2..n-3 | 1,3..n-2 | n-1
        cols=[c for c in range(0,n-2,2)]+[c for c in range(1,n-1,2)]+[n-1]
        sc=[r*n+c for c in cols for r in range(h)]+[N-1]
        for r in range(1,8 if n*h<=10 else 6):
            q,s=divmod(r,3); w=4*q+2*s
            a=play(N,A,sc,r,False,w+1)
            if a[0]!=w: print('BELL ord',n,h,r,a,w)
            if s==0 and a[1]!=3: print('BELL count',n,h,r,a)
            if n*h<=10 or r<=3:
                b=play(N,A,sc,r,True,w)
                if b is None or b[0]!=w: print('BELL early',n,h,r,b,w)
                elif s==0:
                    M=[x for x in S if desc(x,sc) in(1,3)]
                    assert len(M)==1; 
                    if b[1]!=3*gaps(M[0],sc,N)**q: print('BELL early count',n,h,r,b)
            tot+=1
        for _ in range(25):
            p=list(range(N)); random.shuffle(p)
            M=[x for x in S if desc(x,p) in(1,3)]
            if len(M)%2==0: print('BELL parity',n,h)
            a=play(N,A,p,3,False,5)
            if a!=(4,3*len(M)): print('BELL 3M',n,h,a,len(M))
            b=play(N,A,p,3,True,4)
            if b!=(4,3*sum(gaps(x,p,N) for x in M)): print('BELL early sum',n,h,b)
            r=random.choice([1,2,4,5]); q,s=divmod(r,3)
            if play(N,A,p,r,False,4*q+2*s) is None: print('BELL worst beaten',n,h,r)
            tot+=1
    print('bells cases',tot)
def desc(x,sc):
    p={k:i for i,k in enumerate(sc)}; return sum(p[x[(i+1)%4]]<p[x[i]] for i in range(4))
def gaps(x,sc,N):
    p=sorted(sc.index(k) for k in x); return (p[1]-p[0])*(p[2]-p[1])*(p[3]-p[2])*(p[0]+N-p[3])
def test_shuttle():
    def T(a,b,c,rs=(1,2)):
        n=a+b+c; x=([0]*a+[1]*b+[0]*c+[1]*a+[0]*b+[1]*c)  # complemented stream
        P=2*n
        x=x+x
        out={}
        for r in rs:
            worst=0
            for W in itertools.combinations(range(n),r):
                if W[0]!=0: continue # phase shift covers it
                occ={}
                for t in range(P): occ.setdefault(tuple(x[t+w] for w in W),[]).append(t)
                if r==2 and len(occ)<4: worst=None; break
                for l in occ.values():
                    worst=max(worst,max((l[(i+1)%len(l)]-l[i]-1)%P for i in range(len(l))) if len(l)>1 else P-1)
            out[r]=worst
        return out
    N=0
    for n in range(3,31):
        val={}
        for a in range(1,n//3+1):
            for b in range(a,(n-a)//2+1):
                c=n-a-b
                if c<b: continue
                o=T(a,b,c,(1,2,3) if n<=14 else (1,2)); N+=1
                if a==c:
                    if o[2] is not None: print('SH cover',a,b,c)
                    continue
                e=a if a==b or b==c else 0
                want={1:c,2:2*n-min(2*(a+b),c-e)}
                if 3 in o: want[3]=2*n-1
                if o!=want: print('SHUTTLE',a,b,c,o,want)
                val[a,b,c]=o
        if n>=8:
            m=min(v[2] for v in val.values()); w=2*n//3
            if m!=2*n-w or m!=-(-4*n//3): print('SH min',n,m)
            opt={k for k,v in val.items() if v[2]==m}
            pred={tuple(sorted((a,M-a,n-M))) for M in range(-(-w//2),n-w+1) for a in range(1,(M+1)//2) if 2*a<M}
            if opt!=pred: print('SH opt',n,opt^pred)
            for k in range(-(-(n+3)//3),w+1):
                z=[v[2] for v in val.values() if v[1]<=k]
                if not z or min(z)!=2*n-k: print('SH joint',n,k)
    print('shuttle layouts',N)
test_switch(); test_shuttle(); test_bells()
