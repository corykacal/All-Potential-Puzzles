from pr import *
import random, time
random.seed(7)
def fl(v,i): return v[:i]+(1-v[i],)+v[i+1:]
def median_ok(R):
    """every component of the graph of R is a median graph"""
    f=rule_steps(R);k,lab=comps(R,lambda v:(w for _,w in f(v)))
    for c in range(k):
        C=[v for v in R if lab[v]==c];d={}
        for s in C:
            D={s:0};q=[s]
            for x in q:
                for _,y in f(x):
                    if y not in D: D[y]=D[x]+1;q.append(y)
            d[s]=D
        for a,b,e in combinations(C,3):
            if sum(d[a][m]+d[m][b]==d[a][b] and d[b][m]+d[m][e]==d[b][e] and d[a][m]+d[m][e]==d[a][e] for m in C)!=1: return False
    return True
def parts(R,i):
    """regions (sets of settings) and walls (sets of settings with switch i off and on) of switch i"""
    S=set(R);n=len(next(iter(R)))
    nb=lambda v:(fl(v,j) for j in range(n) if j!=i and fl(v,j) in S)
    k,l=comps(R,nb);reg=[frozenset(v for v in R if l[v]==c) for c in range(k)]
    Wv=[v for v in R if fl(v,i) in S and v[i]==0]
    k,l=comps(Wv,lambda v:(w for w in nb(v) if fl(w,i) in S))
    return reg,[frozenset(v for v in Wv if l[v]==c) for c in range(k)]
def meets(S,i,a,j,b):
    """places (kind,set): region or wall. Common point of the complex."""
    (ka,A),(kb,B)=a,b
    if ka=='r' and kb=='r': return bool(A&B)
    if ka=='w' and kb=='r': return any(v in B and fl(v,i) in B for v in A)
    if ka=='r': return meets(S,j,b,i,a)
    return any(v[j]==0 and fl(v,j) in A and v in B and fl(v,i) in B for v in A)   # square with both directions
def build(R,short=False):
    R=sorted(R);S=set(R);n=len(R[0]);tr=[];rd=[];bad={};hid=[];plc=[]
    for i in range(n):
        reg,wal=parts(R,i);plc.append((reg,wal))
    vis=[];
    for i in range(n): tr.append((2,path(2)))
    own={}
    for i in range(n):
        reg,wal=plc[i]
        if short and len(wal)<=1: 
            own[i]=(i,{next(iter(r))[i]:('r',r) for r in reg});continue
        P=[('r',r) for r in reg]+[('w',w) for w in wal];e=[]
        for a,w in enumerate(wal):
            for v in(next(iter(w)),): e+= [(len(reg)+a,next(x for x,r in enumerate(reg) if u in r)) for u in(v,fl(v,i))]
        own[i]=(len(tr),dict(enumerate(P)));tr.append((len(P),e))
        x=own[i][0]
        for a,p in enumerate(P):
            if p[0]=='r':
                val=next(iter(p[1]))[i];bad.setdefault((i,x),set()).add((1-val,a))
    for i,j in combinations(range(n),2):
        (x,P),(y,Q)=own[i],own[j]
        for a in range(tr[x][0]):
            for b in range(tr[y][0]):
                if a not in P or b not in Q or not meets(S,i,P[a],j,Q[b]):
                    if x<y: bad.setdefault((x,y),set()).add((a,b))
                    else: bad.setdefault((y,x),set()).add((b,a))
    if short:   # value never shown by a switch that stands for itself must collide with every place of some other part
        for i,(x,P) in own.items():
            if x==i:
                for a in(0,1):
                    if a not in P:
                        for y in range(len(tr)):
                            if y!=x:
                                for b in range(tr[y][0]): bad.setdefault((min(x,y),max(x,y)),set()).add((a,b) if x<y else (b,a))
    return M(tr,bad,[[0,1]]*n),sum(len(w) for _,w in plc),max((len(p[1]) for p in plc)),tr
def cubes(R):
    S=set(R);n=len(R[0]);t=0
    for v in R:
        for r in range(n+1):
            for T in combinations([i for i in range(n) if v[i]==0],r):
                if all(tuple(1 if i in T and b[T.index(i)] else v[i] for i in range(n)) in S for b in product((0,1),repeat=r)): t+=2**r
    return t
def check(R):
    R=sorted(R);n=len(R[0]);m,w,_,tr=build(R);k,_,b=rb1(R)
    assert exact(m,R),('exact',R)
    K,_,B=mb1(m);assert K==k and not any(B),('loop',R,B)
    assert sum(t[0] for t in tr)==2*n+2*w+n*k,('positions',R)
    assert len(m.poses)==cubes(R),('poses',R)
    if k==1:
        m,_,_,tr=build(R,True);e=exact(m,R)
        if n>=2:
            assert e and mb1(m)[0]==1 and mb1(m)[2]==[0],('short',R)
        elif not e: print('short form fails for one switch',R,'poses',m.poses)
if __name__=='__main__':
    for n in(1,2,3):
        V=list(product((0,1),repeat=n));c=0
        for m in range(1,1<<(1<<n)):
            R=[V[i] for i in range(1<<n) if m>>i&1]
            if corner(R) is None and median_ok(R): check(R);c+=1
        print('switches',n,'rules',c,flush=True)
    T=time.time();cnt={};br=0
    while time.time()-T<150:
        n=random.choice((4,4,5,5,6));V=list(product((0,1),repeat=n));R=[random.choice(V)];big=random.randint(3,16)
        for _ in range(80):
            if len(R)>=big: break
            v=random.choice(V) if random.random()<.15 else fl(random.choice(R),random.randrange(n))
            if v in R: continue
            Q=R+[v]
            if corner(Q) is None and median_ok(Q): R=Q
        check(R);cnt[n]=cnt.get(n,0)+1
    print('random rules',cnt)
