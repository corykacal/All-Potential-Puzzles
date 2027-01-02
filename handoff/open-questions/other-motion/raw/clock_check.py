"""Small cases for SelfMovers.lean: random timed mechanisms, all statements tested by search."""
import random, itertools, sys
from collections import deque
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)

def after(t,s,n):
    for _ in range(n): s=t[s]
    return s

def reach(N,act,t,s):
    seen={s};q=[s]
    while q:
        a=q.pop()
        for b in list(act[a])+[t[a]]:
            if b not in seen: seen.add(b);q.append(b)
    return seen

def again(N,act,t):
    # s' possible from s at arbitrarily late times: on the final cycle
    R=[]
    for s in range(N):
        out=set()
        for n in range(N,2*N+1): out|=set(act[after(t,s,n)])
        R.append(out)
    return R

def calm(N,act,t,G):
    # least fixed point of the definition, N replaced by every bound up to 2N
    W=set(s for s in range(N) if any(after(t,s,n) in G for n in range(2*N)))
    ch=True
    while ch:
        ch=False
        for s in range(N):
            if s in W: continue
            if all(any(set(act[after(t,s,n)])&W for n in range(K,K+2*N)) for K in range(2*N)):
                W.add(s);ch=True
    return W

# partition refinement for timed twins: look, closure under plays (n,k)
def twins(N,act,t,look):
    ch=lambda a,b:0 if look[a]==look[b] else 1
    # plays with few ticks and changes: use one-step weak relation, n in {0,1}, k up to 3
    def plays(s):
        res={(0,0,s)};q=[(0,0,s)]
        while q:
            n,k,a=q.pop()
            for b in act[a]:
                x=(n,k+ch(a,b),b)
                if x[1]<=3 and x not in res: res.add(x);q.append(x)
            x=(n+1,k+ch(a,t[a]),t[a])
            if x[0]<=1 and x[1]<=3 and x not in res: res.add(x);q.append(x)
        return res
    P=[plays(s) for s in range(N)]
    cl=list(look)
    while True:
        sig=[(cl[s],frozenset((n,k,cl[u]) for n,k,u in P[s])) for s in range(N)]
        ids={};new=[ids.setdefault(x,len(ids)) for x in sig]
        if len(set(new))==len(set(cl)): return new,P,ch
        cl=new

cnt=[0,0,0]
for trial in range(3000):
    N=random.randint(1,5)
    act=[[b for b in range(N) if b!=a and random.random()<.3] for a in range(N)]
    t=[random.randrange(N) for _ in range(N)]
    A=again(N,act,t)
    ok_all=True
    for g in range(N):
        W=calm(N,act,t,{g})
        for s in range(N):
            seen={s};q=[s]
            while q:
                a=q.pop()
                for b in A[a]:
                    if b not in seen: seen.add(b);q.append(b)
            assert (s in W)==any(after(t,u,n)==g for u in seen for n in range(2*N))
            if (g in reach(N,act,t,s)) and s not in W: ok_all=False
    acts=all(a in calm(N,act,t,{b}) for a in range(N) for b in act[a])
    assert ok_all==acts
    cnt[0]+=ok_all
    # box criterion: compare T with the still box of its acts directly
    look=[random.randrange(2) for _ in range(N)]
    cl,P,ch=twins(N,act,t,look)
    crit=all(any(n==1 and k==0 and cl[u]==cl[s] for n,k,u in P[s]) and
             any(n==0 and k==ch(s,t[s]) and cl[u]==cl[t[s]] for n,k,u in P[s]) for s in range(N))
    # direct: union of T and still box of acts, twins across
    act2=act+[[b+N for b in act[a]] for a in range(N)]
    t2=t+[a+N for a in range(N)]
    cl2,_,_=twins(2*N,act2,t2,look+look)
    direct=all(cl2[s]==cl2[s+N] for s in range(N))
    assert crit==direct,(N,act,t,look)
    cnt[1]+=crit
print("calm/box ok",cnt)

# double push
for F in range(1,7):
  for H in range(F+1,2*F+1):
    for c in range(0,4):
      for g in range(0,15):
        assert (max(0,F-g*c)+F>=H)==(g*c<=2*F-H)
# filter relation
for trial in range(4000):
    n=random.randint(1,5)
    R=[[i==j or random.random()<.4 for j in range(n)] for i in range(n)]
    trans=all(not(R[i][j] and R[j][k]) or R[i][k] for i in range(n) for j in range(n) for k in range(n))
    comp=all(not(R[i][k] and R[j][k]) or R[i][j] or R[j][i] for i in range(n) for j in range(n) for k in range(n))
    if not(trans and comp): continue
    h=[sum(R[i]) for i in range(n)]
    for x in range(n):
        seen={x};q=[x]
        while q:
            a=q.pop()
            for b in range(n):
                if b not in seen and (R[a][b] or R[b][a]) and h[b]<=h[x]: seen.add(b);q.append(b)
        assert seen=={y for y in range(n) if R[x][y]}
    cnt[2]+=1
print("filter",cnt[2])
