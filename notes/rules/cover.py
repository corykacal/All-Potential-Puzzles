# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools, sys, time
N=int(sys.argv[1]); mode=sys.argv[2]; cap=float(sys.argv[3])
full=(1<<(1<<N))-1
IN=[sum(1<<x for x in range(1<<N) if not x>>i&1) for i in range(N)]
def mk(P,v):
    m=full
    for i,b in zip(P,v): m&=(full&~IN[i]) if b else IN[i]
    return m
rules=[(P,v,mk(P,v)) for w in (2,3) for P in itertools.combinations(range(N),w) for v in itertools.product((0,1),repeat=w)]
def name(r): return ''.join(chr((65 if b else 97)+i) for i,b in zip(r[0],r[1]))
pairs=[(IN[i],1<<i) for i in range(N)]
def near(S):
    n=0
    for lo,s in pairs: n|=(S&lo)<<s|S>>s&lo
    return n
def dist(A,t):
    seen=fr=1;d=0
    while fr:
        if fr&t: return d
        fr=near(fr)&A&~seen; seen|=fr; d+=1
    return -1
def route(A,t):
    """interior of one shortest path and its length"""
    lay=[1];seen=1
    while not lay[-1]&t:
        f=near(lay[-1])&A&~seen
        seen|=f; lay.append(f)
    at=lay[-1]&t; at&=-at; out=0
    for f in lay[-2:0:-1]:
        at=near(at)&f; at&=-at; out|=at
    return len(lay)-1,out
def cover(R,t,L,M):
    """least list from R (all miss the path) making distance L"""
    seen={}
    def go(A,left,used):
        d,Q=route(A,t)
        if d>=L: return used
        if left==0: return None
        if seen.get(A,-1)>=left: return None
        seen[A]=left
        for r in R:
            if r[2]&Q:
                x=go(A&~r[2],left-1,used+[r])
                if x is not None: return x
        return None
    for m in range(0,M+1):
        seen.clear()
        x=go(full,m,[])
        if x is not None: return x
    return None
tr=list(itertools.combinations(range(N),3))
cube=[[mk(T,[v>>i&1 for i in T]) for v in range(1<<N)] for T in tr]
byL={}
def go(path,used,U):
    v=path[-1];L=len(path)-1
    if mode=='any' or v==(1<<N)-1:
        byL.setdefault(L,[]).append(tuple(path))
    for i in range(min(used+1,N)):
        w=v^1<<i
        if L and w==path[-2]: continue
        V=[u|c[w] for u,c in zip(U,cube)]
        A=full
        for u in V: A&=u
        if dist(A,1<<w)==L+1: go(path+[w],max(used,i+1),V)
go([0],0,[c[0] for c in cube])
best={}
t0=time.time()
top=99
for L in sorted(byL,reverse=True):
    if L<N: break
    for P in byL[L]:
        pm=sum(1<<x for x in P)
        R=[r for r in rules if not r[2]&pm]
        R=[r for r in R if not any(q is not r and q[2]|r[2]==q[2] for q in R)]
        x=cover(R,1<<P[-1],L,min(top,12)-1)
        if x is not None and len(x)<top:
            top=len(x); best[L]=(top,' '.join(map(name,x)),''.join(chr(97+(a^b).bit_length()-1) for a,b in zip(P,P[1:])))
            print(L,best[L],round(time.time()-t0,1),flush=True)
        if time.time()-t0>cap: print('CUT at',L); sys.exit()
print('done',round(time.time()-t0,1))
