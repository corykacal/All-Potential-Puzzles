import random, itertools, sys
from collections import deque
INF=99
def orbit(K,m,a,b):
    """min reversals from every (pos,mask) to goal at each p; 0-1 BFS backwards is awkward, do forward per start"""
    # positions 0..m-1 gaps; moving right from gap p crosses mark p, to gap p+1; left from p crosses mark p-1
    op=[0]*m; cl=[0]*m
    for j in range(K): op[a[j]]|=1<<j; cl[b[j]]|=1<<j
    full=(1<<K)-1
    def step(p,s,d):
        q=p if d==1 else (p-1)%m
        s=(s|op[q])&~cl[q]
        return ((p+1)%m if d==1 else q), s
    return step,full
def dist_from(K,m,a,b,start):
    step,full=orbit(K,m,a,b)
    D={}
    dq=deque()
    for d in(1,-1): D[(start[0],start[1],d)]=0; dq.append((start[0],start[1],d))
    while dq:
        x=dq.popleft(); p,s,d=x; c=D[x]
        q,t=step(p,s,d)
        if D.get((q,t,d),INF)>c: D[(q,t,d)]=c; dq.appendleft((q,t,d))
        if D.get((p,s,-d),INF)>c+1: D[(p,s,-d)]=c+1; dq.append((p,s,-d))
    res=[INF]*m
    for (p,s,d),c in D.items():
        if s==full: res[p]=min(res[p],c)
    return res
def reachable(K,m,a,b):
    step,full=orbit(K,m,a,b)
    # legit states: all reachable from any (p, s) -- start from arbitrary masks allowed? take states after moving from all masks
    return [(p,s) for p in range(m) for s in range(full+1)]
def quick(K,m,a,b,p):
    R=[];L=[]
    H=[]
    for j in range(K):
        ra=(a[j]-p)%m+1; rb=(b[j]-p)%m+1
        la=(p-1-a[j])%m+1; lb=(p-1-b[j])%m+1
        H.append((1 if ra<rb else -1,min(ra,rb),min(la,lb)))
    for x in H:
        for y in H:
            if x[0]==1 and y[0]==-1 and x[1]>=y[1] and x[2]<=y[2]: return INF
    # forced orders: j after k required if k before j is only option
    def must_before(u,v): # u must be opened before v
        # u before v possible iff v's swing does not close u ; v before u impossible
        if u[0]==v[0]: return False
        # v before u (u after v) possible: u swing on side u; for u right: rho_u<rho_v ; u left: lam_u<lam_v
        i=1 if u[0]==1 else 2
        return not (u[i]<v[i])
    best=INF
    for f in(1,-1):
        lvl={}
        def g(j,seen=()):
            if j in lvl: return lvl[j]
            n=0
            for k in range(K):
                if must_before(H[k],H[j]): n=max(n,g(k)+1)
            side=f if n%2==0 else -f
            if side!=H[j][0]: n+=1
            lvl[j]=n; return n
        best=min(best,max(g(j) for j in range(K)))
    return best
if __name__=='__main__':
    random.seed(5); cnt=0; worst={}
    def test(K,m,a,b,allstarts):
        global cnt
        cnt+=1
        full=(1<<K)-1
        st=[(p,s) for p in range(m) for s in range(full+1)] if allstarts else [(p,0) for p in range(m)]+[(random.randrange(m),random.randrange(full+1)) for _ in range(5)]
        mx=[0]*m; w=0
        for s in st:
            r=dist_from(K,m,a,b,s)
            mx=[max(x,y) for x,y in zip(mx,r)]
            w=max(w,min(r))
        q=[quick(K,m,a,b,p) for p in range(m)]
        assert [x>=INF for x in mx]==[x>=INF for x in q],(K,m,a,b,mx,q)
        assert mx==q,('count',K,m,a,b,mx,q)
        if w<INF:
            assert w<=max(K-2,0),('bound',K,m,a,b,w)
            worst[K]=max(worst.get(K,0),w)
    for K in(1,2,3):
        for m in range(2,7):
            for c in itertools.product([(x,y) for x in range(m) for y in range(m) if x!=y],repeat=K):
                if K==3 and random.random()>0.12: continue
                test(K,m,[x[0] for x in c],[x[1] for x in c],m<=4)
    print(cnt,worst)
    for K in(4,5,6):
        for _ in range(1500 if K<6 else 400):
            m=random.randint(3,2*K)
            c=[random.sample(range(m),2) for _ in range(K)]
            test(K,m,[x[0] for x in c],[x[1] for x in c],False)
        print(K,cnt,worst)
    for K in range(2,9):
        m=2*K; seq=[('l',j) for j in range(K,0,-1)]+[('r',j) for j in range(1,K+1)]
        pos={x:i for i,x in enumerate(seq)}
        a=[pos['l' if j%2 else 'r',j] for j in range(1,K+1)]; b=[pos['r' if j%2 else 'l',j] for j in range(1,K+1)]
        print('nested',K,min(min(dist_from(K,m,a,b,(p,0))) for p in range(m)))
