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

cap=int(sys.argv[3])
def canon(fl):
    m={}
    return tuple(m.setdefault(i,len(m)) for i in fl)
def closed(path):
    A=full
    for c in cube:
        u=0
        for v in path: u|=c[v]
        A&=u
    return A
def least(fl,low):
    path=[0]
    for i in fl: path.append(path[-1]^1<<i)
    L=len(fl)
    if dist(closed(path),1<<path[-1])!=L: return None
    pm=sum(1<<x for x in path)
    R=[r for r in rules if not r[2]&pm]
    R=[r for r in R if not any(q is not r and q[2]|r[2]==q[2] for q in R)]
    for m in range(low,cap+1):
        x=cover1(R,1<<path[-1],L,m)
        if x is not None: return len(x),x
    return None

def bits(S):
    while S:
        b=S&-S; yield b; S^=b
def cover1(R,t,L,m):
    masks=[r[2] for r in R]
    weight={1<<x:sum(q>>x&1 for q in masks) for x in range(1<<N)}
    def route(A):
        lay=[1];seen=1
        while not lay[-1]&t:
            if len(lay)>=L: return None
            f=near(lay[-1])&A&~seen
            seen|=f; lay.append(f)
        at=t; out=0
        for f in lay[-2:0:-1]:
            at=min(bits(near(at)&f),key=weight.get); out|=at
        return out
    seen={}
    def go(A,left,used):
        B=A; need=0; first=None
        while True:
            Q=route(B)
            if Q is None: break
            need+=1
            if need>left: return None
            H=[k for k,q in enumerate(masks) if q&Q]
            if first is None or len(H)<len(first): first=H
            for k in H: B&=~masks[k]
        if need==0: return used
        if seen.get(A,-1)>=left: return None
        seen[A]=left
        for k in first:
            x=go(A&~masks[k],left-1,used+[R[k]])
            if x is not None: return x
    return go(full,m,[])
t0=time.time()
S={():0}
L=0
while S:
    print(L,len(S),{k:sum(v==k for v in S.values()) for k in sorted(set(S.values()))},round(time.time()-t0,1),flush=True)
    new={}
    wit={}
    for fl,r in S.items():
        for i in range(min(max(fl,default=-1)+2,N)):
            if fl and fl[-1]==i: continue
            g=fl+(i,)
            suf=canon(g[1:])
            if suf not in S: continue
            x=least(g,max(r,S[suf]))
            if x:
                new[g]=x[0]
                if x[0] not in wit: wit[x[0]]=(' '.join(map(name,x[1])),''.join(chr(97+j) for j in g))
    S=new; L+=1
    if wit: print('   ',min(wit),wit[min(wit)])
