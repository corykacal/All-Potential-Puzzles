"""Check the spring machine: core lemma design. X states, side, U, D."""
import random,sys
def build(X,side,U,D):
    def rank(f,x):
        k=0
        while f.get(x) is not None:
            x=f[x];k+=1
            assert k<=len(X)
        return k
    N=len(X)
    u={x:rank(U,x) for x in X}; d={x:rank(D,x) for x in X}
    M=max(max(u.values()),max(d.values()))+1
    return N,u,d,M
def machine(X,side,U,D):
    N,u,d,M=build(X,side,U,D)
    g=2*M; B=10*M*M*3+10; K=20*B
    b={x:B-u[x] for x in X}; a={x:-(B-d[x]) for x in X}   # trigger heights
    parts=[('m',x) for x in X]+[('u',x) for x in X if U.get(x) is not None]+[('d',x) for x in X if D.get(x) is not None]
    arm={};hi={};lo={};bond={}
    for x in X:
        arm['m',x]=1 if side[x] else -1
        r=u[x] if side[x] else d[x]
        hi['m',x]=-3*B+2*g*r; lo['m',x]=hi['m',x]-1
    for p in parts:
        if p[0]=='u':
            y=U[p[1]]; arm[p]=1; hi[p]=hi['m',y]+g; lo[p]=hi['m',y]
        if p[0]=='d':
            y=D[p[1]]; arm[p]=-1; hi[p]=hi['m',y]+g; lo[p]=hi['m',y]
    def bnd(p,q):
        if p==q: return 0
        for r,m in ((p,q),(q,p)):
            if r[0]!='m' and m[0]=='m':
                h=b[r[1]] if r[0]=='u' else -a[r[1]]
                y=(U if r[0]=='u' else D)[r[1]]
                if m[1]==r[1]: return hi[r]-h
                if m[1]==y: return hi[m]-h
        return -K
    return parts,arm,hi,lo,bnd,a,b,B
def check(X,side,U,D):
    parts,arm,hi,lo,bnd,a,b,B=machine(X,side,U,D)
    for p in parts: assert lo[p]<hi[p]
    def settle(h,s):
        tr=0
        while True:
            w=[]
            for p in parts:
                F=arm[p]*h+sum(bnd(p,q) for q in s)
                if p in s and F<=lo[p]: w.append(p)
                if p not in s and F>=hi[p]: w.append(p)
            if not w: return s,tr
            assert len(w)==1,(h,s,w)
            s=s^{w[0]}; tr+=1
    top=B+1
    for x in X:
        s=frozenset([('m',x)])
        for h in range(a[x]+1,b[x]):
            if abs(h)<B-50 and h%7: continue
            assert settle(h,s)==(s,0)
        t,_=settle(b[x],s)
        y=U.get(x); assert t==frozenset([('m',y if y is not None else x)]),(x,t)
        t,_=settle(a[x],s)
        y=D.get(x); assert t==frozenset([('m',y if y is not None else x)]),(x,t)
    return len(parts)
def rnd(n):
    X=list(range(n)); side={x:random.random()<.5 for x in X}
    pu=X[:];random.shuffle(pu); pd=X[:];random.shuffle(pd)
    U={};D={}
    for i,x in enumerate(pu):
        c=[y for y in pu[i+1:] if side[y]]
        if c and random.random()<.9: U[x]=random.choice(c)
    for i,x in enumerate(pd):
        c=[y for y in pd[i+1:] if not side[y]]
        if c and random.random()<.9: D[x]=random.choice(c)
    return X,side,U,D
if __name__=="__main__":
    random.seed(1)
    for t in range(60):
        n=random.randint(2,6); check(*rnd(n))
    print("ok")
