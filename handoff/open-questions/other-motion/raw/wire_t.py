import itertools,sys
def dist(T,n,u,v):
    # T[i] tuple pattern on j<i
    if n==0: return 0
    if u[n-1]==v[n-1]: return dist(T,n-1,u[:n-1],v[:n-1])
    w=T[n-1]
    return dist(T,n-1,u[:n-1],w)+1+dist(T,n-1,w,v[:n-1])
def bfs(T,n,s):
    d={s:0};q=[s]
    for x in q:
        for i in range(n):
            if x[:i]==T[i]:
                y=x[:i]+(1-x[i],)+x[i+1:]
                if y not in d: d[y]=d[x]+1;q.append(y)
    return d
def allT(n): return itertools.product(*[list(itertools.product((0,1),repeat=i)) for i in range(n)])
for n in range(1,5):
    full=0;best=0;arg=[];exp=0;tot=0;hist={}
    for T in allT(n):
        tot+=1
        m=0
        for s in itertools.product((0,1),repeat=n):
            d=bfs(T,n,s); assert len(d)==2**n
            for t,k in d.items():
                assert k==dist(T,n,s,t); m=max(m,k)
        cond=all(T[i+1][:i-1]==T[i][:i-1] and T[i+1][i-1]!=T[i][i-1] for i in range(1,n-1))
        assert (m==2**n-1)==cond,(T,m)
        full+=cond
        k=dist(T,n,(1,)*n,(0,)*n)
        hist[k]=hist.get(k,0)+1
        if k>best: best=k;arg=[]
        if k==best: arg.append(T)
    print(n,tot,full,best,len(arg),arg[:3],hist)
def fam(f,n):
    T=[tuple(1 if j in f(i) else 0 for j in range(i)) for i in range(n)]
    return [dist(T[:m],m,(1,)*m,(0,)*m) for m in range(1,n+1)]
for name,f in dict(one=lambda i:{i-1},two=lambda i:{i-1,i-2},three=lambda i:{i-1,i-2,i-3},onlysecond=lambda i:{i-2},none=lambda i:set(),all=lambda i:set(range(i)),binary=lambda i:{(i-1)//2} if i else set()).items():
    print(name,fam(f,14))
