import sys, itertools, time
sys.path.insert(0,'/tmp/w/twodials/pylib')
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def grid(a,b,wa,wb):
    """adjacent cell pairs; wa: first coordinate wraps; wb: second wraps"""
    E=set()
    for i in range(a):
        for j in range(b):
            for (k,l,ok) in ((i+1,j,wa),(i,j+1,wb)):
                if k==a:
                    if not wa: continue
                    k=0
                if l==b:
                    if not wb: continue
                    l=0
                if (k,l)!=(i,j): E.add(tuple(sorted(((i,j),(k,l)))))
    return sorted(E)
def solve_minor(a,b,wa,wb,pairs,k,depth,limit=None,sym=True):
    E=grid(a,b,wa,wb); C=[(i,j) for i in range(a) for j in range(b)]
    N={c:[] for c in C}
    for u,v in E: N[u].append(v); N[v].append(u)
    cnt=itertools.count(1)
    x={(c,r):next(cnt) for c in C for r in range(k)}
    d={(c,t):next(cnt) for c in C for t in range(depth+1)} # dist<=t
    root={c:next(cnt) for c in C}
    cl=[]
    for c in C:
        for r,s in itertools.combinations(range(k),2): cl.append([-x[c,r],-x[c,s]])
        cl.append([-d[c,0],root[c]]);cl.append([-root[c]]+[x[c,r] for r in range(k)])
        for r in range(k): cl.append([-x[c,r],d[c,depth]])
        for t in range(1,depth+1):
            aux=[]
            for n in N[c]:
                # via n
                v=next(cnt); aux.append(v)
                cl.append([-v,d[n,t-1]])
                for r in range(k): cl.append([-v,-x[c,r],x[n,r]])
            cl.append([-d[c,t],d[c,t-1]]+aux)
    for r in range(k):
        for c,e in itertools.combinations(C,2): cl.append([-root[c],-root[e],-x[c,r],-x[e,r]])
    if sym:
        for i,c in enumerate(C):
            for r in range(1,k): cl.append([-x[c,r]]+[x[C[j],r-1] for j in range(i)])
    for r,s in pairs:
        y=[]
        for u,v in E:
            for p,q in ((u,v),(v,u)):
                w=next(cnt); y.append(w); cl.append([-w,x[p,r]]); cl.append([-w,x[q,s]])
        cl.append(y)
    with Cadical153(bootstrap_with=cl) as S:
        ok=S.solve()
        if not ok: return None
        m=set(l for l in S.get_model() if l>0)
    return [[next((r for r in range(k) if x[(i,j),r] in m),-1) for j in range(b)] for i in range(a)]
if __name__=='__main__':
    k=int(sys.argv[1]); wa,wb=int(sys.argv[2]),int(sys.argv[3]); mx=int(sys.argv[4])
    for n in range(k,mx+1):
        for a in range(1,n+1):
            if n%a: continue
            b=n//a
            if wa==wb and a>b: continue
            t=time.time(); r=solve_minor(a,b,wa,wb,list(itertools.combinations(range(k),2)),k,(lambda m:max(1,(n-m*(k-1))//2))(2 if k>=6 else 1))
            print(n,a,b,'yes' if r else 'no',round(time.time()-t,2),flush=True)
            if r:
                for row in r: print('   ',' '.join('.' if v<0 else str(v) for v in row))
