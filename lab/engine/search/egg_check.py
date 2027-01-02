# Egg. Second solver for four width sets. Run: python egg_check.py
# Independent egg solver: a layer is a set of wedges (start,size,kind) instead of egg2.cpp's per-unit strings.
import sys
from collections import deque, Counter
def run(U,top,bot):
    h=U//2
    def lay(s,k):
        p=0; L=[]
        for ch in s: L.append((p,int(ch),k)); p+=int(ch)
        assert p==U; return frozenset(L)
    s0=(lay(top,'P'),lay(bot,'B'))
    spin=lambda L,k: frozenset(((a+k)%U,n,t) for a,n,t in L)
    def straddles(L): # any wedge crossing the vertical cut at 0 or h
        for a,n,t in L:
            for cut in (0,h,U):
                if a<cut<a+n: return True
        return False
    def moves(s):
        T,B=s
        for k in range(1,U): yield (spin(T,k),B)
        for k in range(1,U): yield (T,spin(B,k))
        if not straddles(T) and not straddles(B):
            up=[w for w in T if w[0]<h]; dn=[w for w in B if w[0]<h]; turn=lambda w:(h-w[0]-w[1],w[1],w[2])
            yield (frozenset([w for w in T if w[0]>=h]+[turn(w) for w in dn]), frozenset([w for w in B if w[0]>=h]+[turn(w) for w in up]))
    whole=lambda s: len({w[2] for w in s[0]})==1 and len({w[2] for w in s[1]})==1
    seen={s0}; q=deque([s0]); adj={}
    while q:
        s=q.popleft(); adj[s]=list(moves(s))
        for t in adj[s]:
            if t not in seen: seen.add(t); q.append(t)
    d={s:0 for s in seen if whole(s)}; w={s:1 for s in d}; q=deque(d); g=len(d)
    while q:
        s=q.popleft()
        for t in adj[s]:
            if t not in d: d[t]=d[s]+1; w[t]=0; q.append(t)
            if d[t]==d[s]+1: w[t]+=w[s]
    D=max(d.values()); C=Counter(d.values()); canflip=sum(len(a)>2*(U-1) for a in adj.values())/len(adj)
    print(f"{U} units {top}/{bot}: states {len(seen)} whole {g} deepest {D} (states there {C[D]}) fewest shortest {min(w[s] for s in d if d[s]==D)} one turn away {C[1]} flip legal in {100*canflip:.0f}%",flush=True)
run(6,"1122","1122"); run(6,"1113","1122"); run(6,"1113","1113"); run(8,"11114","1223")
