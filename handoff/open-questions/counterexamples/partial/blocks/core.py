"""Shared exact checker: a machine is (n, legal(s), allow(s,t)), a reading is a function on legal states."""
from itertools import product, combinations
def reach_table(states, step, read, Z, K, positions):
    """True iff plays with k changes of the reading match solutions with k moves, for every pair and EVERY k.
    Uses the definition: sets R_k(s). Both sides are eventually periodic; we compare until the joint pair repeats."""
    idx={s:i for i,s in enumerate(states)}
    N=len(states)
    still=[[] for _ in range(N)]; turn=[[] for _ in range(N)]
    for s in states:
        for t in step(s):
            (still if read[s]==read[t] else turn)[idx[s]].append(idx[t])
    if {read[s] for s in states}!=set(positions): return False,'shows'
    # closure under still moves
    clo=[0]*N
    for i in range(N):
        seen=1<<i; st=[i]
        while st:
            a=st.pop()
            for b in still[a]:
                if not seen>>b&1: seen|=1<<b; st.append(b)
        clo[i]=seen
    fib={p:sum(1<<idx[s] for s in states if read[s]==p) for p in positions}
    memo=[0]*N
    nxt=[0]*N
    for i in range(N):
        for b in turn[i]: nxt[i]|=clo[b]
    def grow(S):
        out=0
        while S:
            low=S&-S; out|=nxt[low.bit_length()-1]; S^=low
        return out
    for i,s in enumerate(states):
        A=clo[i]; B=frozenset([read[s]]); seen=set()
        while (A,B) not in seen:
            seen.add((A,B))
            want=0
            for p in B: want|=fib[p]
            if A!=want: return False,(s,len(seen)-1)
            A=grow(A); B=frozenset(q for p in B for q in Z.get(p,()))
    return True,None
def legal_states(n,rules):
    """rules: list of clauses, clause = tuple of (piece, wanted)."""
    return [s for s in range(1<<n) if all(any((s>>i&1)==b for i,b in c) for c in rules)]
def free_step(states):
    S=set(states); n=max(s.bit_length() for s in S) if S else 0
    def step(s):
        return [s^(1<<i) for i in range(n) if s^(1<<i) in S]
    return step
def latch_step(states,l,b,n):
    S=set(states)
    def step(s):
        out=[]
        for i in range(n):
            t=s^(1<<i)
            if t in S and not (i==l and s>>l&1 and not s>>b&1): out.append(t)
        return out
    return step
