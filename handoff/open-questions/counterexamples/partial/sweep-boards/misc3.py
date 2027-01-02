import itertools,math,random,collections
import numpy as np
from scipy.optimize import linprog
random.seed(11)
def sccs(n,adj):
    R=[]
    for s in range(n):
        st=[s];se={s}
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in se: se.add(y);st.append(y)
        R.append(se)
    return R
def dfa():
    def feas(n,k,d,b):
        A=[];B=[]
        for y in range(n):
            for a in range(k):
                r=[0.0]*n
                for x in range(n):
                    if d[x][a]==y:r[x]+=1
                r[y]-=b[a];A.append(r);B.append(0)
        return linprog([1]*n,A_ub=A,b_ub=B,bounds=[(1,None)]*n,method='highs').status==0
    def minimal(n,k,d,f):
        if len(sccs(n,[set(r) for r in d])[0])<n: return False
        c=list(f)
        while True:
            key=[(c[x],)+tuple(c[d[x][a]] for a in range(k)) for x in range(n)]
            m={z:i for i,z in enumerate(sorted(set(key)))};e=[m[z] for z in key]
            if len(m)==len(set(c)): return len(m)==n
            c=e
    def crit(n,k,d):
        R=sccs(n,[set(r) for r in d])
        for D in {frozenset(r) for r in R}:
            if not all(R[x]==set(D) for x in D): continue
            L={y:{a for x in D for a in range(k) if d[x][a]==y} for y in D}
            if all(len(L[y])==1 for y in D) and any(d[x][a]==y and a in L[y] for y in D for x in range(n) if x not in D for a in range(k)): return True
        return False
    s=lambda k:min(s for s in range(99) if k+s<=2**(s+1))
    cnt=hit=0;seenB=collections.Counter()
    W={2:[(2,2)],3:[(3,3,3),(2,3,6),(2,4,4),(6,2,3)],4:[(4,)*4,(2,4,8,8)]}
    T=0
    while cnt<5000 and T<400000:
        T+=1
        k=random.choice((2,3,4));n=random.choice((3,4,5,6,7))
        # bias: pick closed part where each target has one letter
        m=random.randint(1,n-1)
        own=[random.randrange(k) for _ in range(m)]
        d=[]
        for x in range(n):
            r=[]
            for a in range(k):
                if x>=n-m and random.random()<.97:
                    c=[i for i in range(m) if own[i]==a]
                    r.append(n-m+random.choice(c) if c else n-m+random.randrange(m))
                else: r.append(random.randrange(n))
            d.append(r)
        f=[random.randrange(2) for _ in range(n)]
        if not minimal(n,k,d,f): continue
        cnt+=1;c=crit(n,k,d);hit+=c
        for b in W[k]:
            if feas(n,k,d,b)==c: print('DFA',n,k,d,f,b,c)
        N=k+s(k)+1
        if c and n<N: print('DFA below threshold',n,k,d,f)
        seenB[n,k,c]+=1
    print('dfa',cnt,'obstructed',hit,dict(seenB))
def growth():
    bad=0;kinds=collections.Counter()
    for _ in range(4000):
        n=random.randint(2,6);k=random.choice((1,2,3))
        d=[[random.choice((x,min(n-1,x+1),random.randrange(n))) for a in range(k)] for x in range(n)]
        R=sccs(n,[set(r) for r in d])
        if len(R[0])<n: continue
        comp=[frozenset(y for y in R[x] if x in R[y]) for x in range(n)]
        exp=any(sum(d[p][a]==q and comp[p]==comp[q] for p in range(n))>1 for q in range(n) for a in range(k))
        order=sorted(set(comp),key=lambda C:-len(R[next(iter(C))]))
        deg={}
        for C in order:
            g=0
            for q in C:
                for a in range(k):
                    inn=any(d[p][a]==q for p in C)
                    for p in range(n):
                        if p not in C and d[p][a]==q: g=max(g,deg[comp[p]]+inn)
            deg[C]=g
        b=[0]*n;b[0]=1;v={}
        for t in range(1,513):
            b=[max([b[q]]+[sum(b[p] for p in range(n) if d[p][a]==q) for a in range(k)]) for q in range(n)]
            if t in(256,512): v[t]=sum(b)
        r=math.log2(v[512])-math.log2(v[256])
        D=max(deg.values());kinds['exp' if exp else D]+=1
        if exp: ok=r>20
        else: ok=abs(r-D)<.35
        if not ok: bad+=1;print('GROWTH',d,exp,D,r)
    print('growth machines',dict(kinds),'bad',bad)
def pattern():
    c=0
    for L in range(1,7):
        for p in itertools.product(range(3),repeat=L):
            if p[0]!=0: continue
            runs=[len(list(g)) for _,g in itertools.groupby(p)];r=len(runs)
            for H in range(0,11):
                # recurrence on suffix classes: state i needs L-i more; merged if L-i>t
                cls=lambda i,t:0 if L-i>t else i
                # class label 0 = all i with L-i>t ; careful state 0 alone when L<=t
                lab=lambda i,t:('far' if L-i>t else i)
                cnt=collections.Counter({lab(0,H):1})
                for n in range(H):
                    t=H-n
                    new=collections.defaultdict(list);st=collections.Counter()
                    for P,w in cnt.items(): 
                        i=P if P!='far' else 0
                        st[lab(i,t-1)]+=w
                    res=dict(st)
                    for a in range(3):
                        z=collections.Counter()
                        for P,w in cnt.items():
                            if P=='far': V='far'   # any far state stays far after one letter at t-1
                            else: V=lab(P+1 if P<L and p[P]==a else P,t-1)
                            z[V]+=w
                        for U,w in z.items(): res[U]=max(res.get(U,0),w)
                    cnt=collections.Counter(res)
                g=cnt.get(L,0);red=sum(w for U,w in cnt.items() if U!=L)
                k=H-L;c+=1
                if k<0: want=(0,1)
                else: want=(math.comb(k+r,r),sum(l*math.comb(k+j,j) for j,l in enumerate(runs)))
                if (g,red)!=want: print('PATTERN',p,H,(g,red),want)
    print('pattern cases',c)
pattern();growth();dfa()
