# orders on n points: sandwiched interval graph (plane) / rectangle graph (blocks)
import itertools, sys, time
def posets(n):
    """naturally labelled posets up to iso: as tuple of down masks; canonical by perms (n<=6)"""
    seen={}
    def canon(dn):
        best=None
        for pm in itertools.permutations(range(n)):
            m=0
            for v in range(n):
                for u in range(n):
                    if dn[v]>>u&1: m|=1<<(pm[v]*n+pm[u])
            if best is None or m<best: best=m
        return best
    def rec(dn):
        k=len(dn)
        if k==n:
            inv=sorted((bin(dn[v]).count('1'),sum(1 for w in range(n) if dn[w]>>v&1)) for v in range(n))
            seen.setdefault(tuple(inv),{})
            key=canon(dn)
            if key not in seen[tuple(inv)]: seen[tuple(inv)][key]=tuple(dn)
            return
        for S in range(1<<k):
            if all((dn[u]&~S)==0 for u in range(k) if S>>u&1):
                rec(dn+[S])
    rec([])
    return [d for c in seen.values() for d in c.values()]
def interval_graphs(n):
    """all labelled interval graphs as edge masks, from end point sequences"""
    idx={}
    k=0
    for i in range(n):
        for j in range(i+1,n): idx[i,j]=idx[j,i]=k; k+=1
    out=set()
    # sweep: state = (started mask, open mask, edges)
    st={(0,0,0)}
    full=(1<<n)-1
    seen=set(st); stack=list(st)
    while stack:
        s,o,e=stack.pop()
        if s==full: out.add(e); continue
        for v in range(n):
            if not s>>v&1:
                ne=e
                for u in range(n):
                    if o>>u&1: ne|=1<<idx[u,v]
                t=(s|1<<v,o|1<<v,ne)
                if t not in seen: seen.add(t); stack.append(t)
        for v in range(n):
            if o>>v&1:
                t=(s,o&~(1<<v),e)
                if t not in seen: seen.add(t); stack.append(t)
    return out,idx
for n in range(1,7):
    t=time.time()
    P=posets(n); I,idx=interval_graphs(n); I=sorted(I,key=lambda e:bin(e).count('1'))
    plane=box=0; badp=[];badb=[]
    for dn in P:
        cov=comp=0
        for v in range(n):
            for u in range(n):
                if dn[v]>>u&1:
                    comp|=1<<idx[u,v]
                    if not any(dn[v]>>w&1 and dn[w]>>u&1 for w in range(n)): cov|=1<<idx[u,v]
        inc=((1<<(n*(n-1)//2))-1)&~comp
        N=[]
        for e in I:
            if cov&~e==0:
                x=e&inc
                if not any(y&~x==0 for y in N): N=[y for y in N if x&~y]+[x]
        if 0 in N: plane+=1
        else: badp.append(dn)
        if any(a&b==0 for a in N for b in N): box+=1
        else: badb.append(dn)
    print(n,len(P),"interval graphs",len(I),"plane",plane,"blocks",box,round(time.time()-t,1),badp[:3],badb[:3],flush=True)
