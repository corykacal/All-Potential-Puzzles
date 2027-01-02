"""one_plate Theorems 1 and 2 by full scan for small n, own code"""
from core import *
import math,sys,random
def th1(n):
    # left bar i: r k g ; top bar j: r k g ; relay; cyclic choice of sides
    own={}
    for i in range(n):
        for d in range(1,(n-1)//2+1): own[i,(i+d)%n]=('L',i) if d%2 else ('T',(i+d)%n)
    if n%2==0:
        h=n//2; L=sum(1 for d in range(1,(n-1)//2+1) if d%2); T=(n-1)//2-L
        for i in range(h): own[i,i+h]=('L',i) if L<=T else ('T',i+h)
    assert len(own)==n*(n-1)//2 and len({frozenset(k) for k in own})==len(own)
    mk={('L',i):[c for c in own if own[c]==('L',i)] for i in range(n)}|{('T',i):[c for c in own if own[c]==('T',i)] for i in range(n)}
    bars=[]
    for s in 'LT':
        for i in range(n):
            t=(['W'] if i else [])+['r','k']+(['g','D'] if i<n-1 else [])
            c=mk[s,i];B=[]
            for m in range(1<<len(c)):
                if m: B.append(None)
                B+=[(x,frozenset(c[j] for j in range(len(c)) if m>>j&1)) for x in t]
            bars.append(B)
    bars.append([0,1,2]);mx=max(map(len,bars));assert mx<=6*2**((n+2)//4)-1
    def ok(a,x,b,y):
        p,q=bars[a][x],bars[b][y]
        if p is None or q is None: return False
        if b==2*n:
            return (p[0] in 'WD') or (p[0]=='k' if q==1 else not(p[0]=='g' and q==(0 if a<n else 2)))
        if (a<n)==(b<n):
            d=p[0]=='D';w=q[0]=='W'
            if b>a+1: return d or w
            return (d and not w) or (not d and w) or (p[0]==('g') and q[0]=='r')
        i,j=a,b-n
        return not(p[0]==q[0]=='k' and i!=j) or ((i,j) in own and ((i,j) in p[1]|q[1]))
    def dec(p):
        b=[bars[i][x] for i,x in enumerate(p)]
        E=frozenset().union(*[x[1] for x in b[:-1]])
        us=[i for i in range(n) if b[i][0] not in 'WD'];vs=[i for i in range(n) if b[i+n][0] not in 'WD']
        # during a handover the state is read at g/r only when closed; take state from k or r,k,g owner
        z=b[-1]
        if z==0: st={us[0]}
        elif z==2: st={vs[0]}
        else: st={us[0],vs[0]}
        return E,(st.pop() if len(st)==1 else None)
    return [len(b) for b in bars],ok,dec
def test(n,s,ok,dec,tag):
    P=poses(s,ok);by={}
    for p in P: by.setdefault(dec(p)[0],[]).append(p)
    assert len(by)==2**(n*(n-1)//2),(len(by))
    S=set(P)
    for p in P:
        for q in nb(p,S): assert dec(p)[0]==dec(q)[0]
    for E,c in by.items():
        pr,st,co=quotient(c,lambda p:dec(p)[1]); assert not pr,pr[:2]
        assert sorted(st)==list(range(n)) and sorted(t for t,_ in co)==sorted(tuple(sorted(e)) for e in E),(E,[t for t,_ in co])
        L=cubes(c);b=graph_b(n,E);assert sum((-1)**i*len(x) for i,x in enumerate(L))==b[0]-b[1]
    print(tag,'n',n,'bars',len(s),'longest',max(s),'poses',len(P),'puzzles',len(by),flush=True)
for n in (3,4): test(n,*th1(n),'Theorem 1')
def th2(n,N):
    pairs=list(itertools.combinations(range(n),2));m=len(pairs);q=-(-m//N);k=N-2
    pc=[];a=0
    for i in range(k):
        L=m//k+(i<m%k);pc.append(pairs[a:a+L]);a+=L
    own={('u',i):c[:q] for i,c in enumerate(pc)};rest=[e for c in pc for e in c[q:]]
    own['v']=rest[:q];own['z']=rest[q:];assert len(own['z'])<=q
    lat=set(own['z'])
    def copies(t,c):
        B=[]
        for mm in range(1<<len(c)):
            if mm:B.append(None)
            B+=[(x,frozenset(c[j] for j in range(len(c)) if mm>>j&1)) for x in t]
        return B
    bars=[]
    for i,c in enumerate(pc):
        t=[(x,e) for e in c for x in 'krlg']
        if i==k-1:t=t[:-1]
        bars.append(copies((['W'] if i else [])+t+(['D'] if i<k-1 else []),own['u',i]))
    bars.append(copies([(x,i) for i in range(n) for x in 'rkg'][:-1],own['v']));bars.append(copies([0,1,2],own['z']))
    assert max(map(len,bars))<=4*n*n*2**(m/N)
    def ok(a,x,b,y):
        p,w=bars[a][x],bars[b][y]
        if p is None or w is None: return False
        P_,Q=p[0],w[0];F=p[1]|w[1]
        if b<k:
            d=P_=='D';wt=Q=='W'
            if b>a+1:return d or wt
            return (d and not wt) or (not d and wt) or (P_==('g',pc[a][-1]) and Q==('k',pc[b][0]))
        if b==k+1:
            if a==k: return Q==0 or (Q==1 and P_[0]=='k') or (Q==2 and P_[0]!='g')
            if P_ in('W','D'): return True
            if Q==0:return P_[0]!='g'
            if Q==1:
                if P_[0]=='l': return P_[1] not in lat or P_[1] in F
                return P_[0]=='k'
            return True
        if P_ in('W','D') or Q[0]!='k': return True
        c,(i,j)=P_;s=Q[1]
        if c=='k':return s==i
        if c=='l':return s==j and ((i,j) in lat or (i,j) in F)
        return True
    def dec(p):
        b=[bars[i][x] for i,x in enumerate(p)];E=frozenset().union(*[x[1] for x in b])
        us=[x[0] for x in b[:k] if x[0] not in('W','D')];u=us[0];v=b[k][0];z=b[k+1][0]
        if z==0:return E,u[1][0]
        if z==2:return E,v[1]
        return E,(u[1][0] if u[0]=='k' else None)
    return [len(b) for b in bars],ok,dec
for n,Ns in ((2,(3,)),(3,(3,4,5)),(4,(3,4,5,6,7,8))):
    for N in Ns: test(n,*th2(n,N),'Theorem 2')
