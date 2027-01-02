"""Compile tiny random alternating machines into mechanisms; compare 'play forever' in the machine with the compiled puzzles."""
import random,sys,collections
from B2_solver import solve
def machine(rnd,nq,n):
    U=[rnd.random()<.5 for _ in range(nq)]; D={}
    for q in range(nq):
        for s in (0,1):
            D[q,s]=[(rnd.randrange(nq),rnd.randrange(2),rnd.choice((-1,0,1))) if rnd.random()<.8 else None for _ in (0,1)]
    return U,D,n
def trans(M):
    U,D,n=M
    return [(q,p,s,q2,p+d,s2,x,U[q]) for (q,s),l in D.items() for p in range(n) for x,e in enumerate(l) if e for q2,s2,d in [e] if 0<=p+d<n]
def direct(M,init):
    U,D,n=M; T=trans(M); succ={}; todo=[init]
    while todo:
        c=todo.pop()
        if c in succ: continue
        q,p,tape=c; succ[c]=[[],[]]
        for t in T:
            if (q,p,tape[p])==t[:3]:
                d=(t[3],t[4],tape[:p]+(t[5],)+tape[p+1:]); todo.append(d)
                for x in (0,1):
                    if not t[7] or x==t[6]: succ[c][x].append(d)
    W=set(succ)
    while True:
        b={c for c in W if not all(any(d in W for d in row) for row in succ[c])}
        if not b: return init in W
        W-=b
def compile_tokens(M,init,injective):
    U,D,n=M; nq=len(U); T=trans(M)
    toks=[('h',q,p) for q in range(nq) for p in range(n)]+[('c',p,s) for p in range(n) for s in (0,1)]
    home=[('h',init[0],init[1])]+[('c',p,init[2][p]) for p in range(n)]
    R=['o','wa','wb']+(['e%d'%i for i in range(n)] if injective else [])
    Q=[('o',t) for t in home]+[(o,t) for o in R[1:] for t in toks]; ix={q:i for i,q in enumerate(Q)}
    r=tuple(R.index(o) for o,_ in Q); C=[]
    def add(f): C.append(tuple(ix[y] if (y:=f(*x)) is not None else None for x in Q))
    add(lambda o,t: ('wa',t) if o=='o' else None)
    for q,p,s,q2,p2,s2,x,u in T:
        for src in ('wa','wb'):
            for tgt in range(2):
                if u and tgt!=x: continue
                def f(o,t):
                    if o!=src: return None
                    if t[0]=='h': return (('wa','wb')[tgt],('h',q2,p2)) if t[1:]==(q,p) else None
                    if t[1]!=p: return (('wa','wb')[tgt],t)
                    return (('wa','wb')[tgt],('c',p,s2)) if t[2]==s else None
                add(f)
    hm={('h',):home[0],**{('c',p):home[1+p] for p in range(n)}}
    if not injective:
        add(lambda o,t: None if o=='o' else ('o',home[0] if t[0]=='h' else home[1+t[1]]))
        req=[[{1}]]+[[{1},{2},{0}]]*2
    else:
        for src in ('wa','wb'):
            for q in range(nq):
                for p in range(n):
                    add(lambda o,t: None if o!=src or (t[0]=='h' and t[1:]!=(q,p)) else ('e0',home[0] if t[0]=='h' else t))
        for i in range(n):
            for s in (0,1):
                def g(o,t):
                    if o!='e%d'%i: return None
                    if t[0]=='c' and t[1]==i:
                        if t[2]!=s: return None
                        t=home[1+i]
                    if i==n-1: return ('o',t) if t in home else None
                    return ('e%d'%(i+1),t)
                add(g)
        req=[[{1}]]+[[{1},{2},{3}]]*2+[[{4+i}] if i<n-1 else [{0}] for i in range(n)]
        for c in C:
            v=[x for x in c if x is not None]; assert len(v)==len(set(v))
    return r,C,req
def exact_reset(M,init):
    """Total bijections between equal fibers {0,1} x bits; track the image of EVERY hidden pose."""
    U,D,n=M; nq=len(U); T=trans(M)
    bits=[('h',q,p) for q in range(nq) for p in range(n)]+[('c',p,s) for p in range(n) for s in (0,1)]+[('t',i) for i in range(len(T))]
    ix={b:i for i,b in enumerate(bits)}; N=len(bits)
    def vec(*bs):
        v=[0]*N
        for b in bs: v[ix[b]]^=1
        return tuple(v)
    def act(pi,v): return tuple((i,b^v[i]) for i,b in pi)        # the command as a permutation of poses, applied to each pose
    ident=tuple((i,b) for i in range(N) for b in (0,1))
    V=[vec()]; path={}; go={}
    for p in range(n):
        path['d',p]=(('d',p+1) if p<n-1 else 'o',[vec(('c',p,s)) for s in (0,1)])
        path['f',p]=(('f',p+1) if p<n-1 else 'o',[vec(),vec(('c',p,0)),vec(('c',p,1))])
    chk={'w':(('d',0),[vec(('h',q,p)) for q in range(nq) for p in range(n)]),
         'v':(('f',0),[vec(('t',i),('h',t[0],t[1]),('c',t[1],t[2])) for i,t in enumerate(T)])}
    go['w']=[('v',[vec(('t',i)) for i,t in enumerate(T) if not t[7] or t[6]==x]) for x in (0,1)]
    go['v']=[('w',[vec(('t',i),('h',t[0],t[1]),('h',t[3],t[4]),('c',t[1],t[2]),('c',t[1],t[5])) for i,t in enumerate(T)])]
    def reset(o,pi):
        if o=='o': return pi==ident
        nx,cs=path[o] if o in path else chk[o]
        return any(reset(nx,act(pi,v)) for v in cs)
    start=('w',act(ident,vec(('h',init[0],init[1]),*[('c',p,init[2][p]) for p in range(n)])))
    opts={}; todo=[start]; seen={}
    def alive(x):
        if x not in seen: seen[x]=reset(*x)
        return seen[x]
    while todo:
        x=todo.pop()
        if x in opts: continue
        rows=[]
        for nx,cs in go[x[0]]:
            row=[y for v in cs if alive(y:=(nx,act(x[1],v)))]; rows.append(row); todo+=row
        opts[x]=rows
    W={x for x in opts if alive(x)}
    while True:
        b={x for x in W if not all(any(y in W for y in row) for row in opts[x])}
        if not b: return start in W
        W-=b
def coins(M,init):
    """One request per reading; a visible outcome of a nondeterministic command replaces the keeper's choice."""
    r,C,req=compile_tokens(M,init,False); U,D,n=M; C=[tuple(c) for c in C]
    T=trans(M); new=[C[0]]; k=1; by={}
    for t in T:
        for src in (1,2):
            for tgt in range(2):
                if t[7] and tgt!=t[6]: continue
                by[t,src,tgt]=C[k]; k+=1
    for t in T:
        for src in (1,2):
            if not t[7]: new.append(by[t,src,0]); continue
            if t[6]: continue
            for u in T:
                if u[:3]==t[:3] and u[6]==1:
                    a,b=by[t,src,0],by[u,src,1]
                    new.append(tuple(None if x is None else frozenset((x,y)) for x,y in zip(a,b)))
    return r,new,[[{1}],[{1,2}],[{1,2}]]
if __name__=="__main__":
    rnd=random.Random(7); cnt=collections.Counter()
    for k in range(400):
        n=rnd.choice((1,2,2,3)); M=machine(rnd,2 if k%2 else 3,n); init=(0,rnd.randrange(n),tuple(rnd.randrange(2) for _ in range(n)))
        a=direct(M,init)
        for inj in (False,True):
            r,C,req=compile_tokens(M,init,inj); H=frozenset(i for i in range(len(r)) if r[i]==0)
            assert solve(r,C,req,H)[0]==a,(k,inj)
        r,C,req=coins(M,init); assert solve(r,C,req,frozenset(i for i in range(len(r)) if r[i]==0))[0]==a,(k,'coins')
        if n<3: assert exact_reset(M,init)==a,(k,'exact'); cnt['exact']+=1
        cnt[a]+=1
    print("machines won/lost and exact-reset comparisons:",dict(cnt))
