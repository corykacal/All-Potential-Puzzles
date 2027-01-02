from itertools import combinations, product
import sys
def preset_h(n,marks):
    """least interval span (sites-1) h so every window of h+1 bits identifies (x,dir); None if symmetric"""
    bits=[1 if i in marks else 0 for i in range(n)]
    rows=[tuple(bits[(x+e*t)%n] for t in range(n)) for x in range(n) for e in(1,-1)]
    if len(set(rows))<2*n: return None
    lo=1
    for h in range(1,n):
        # window [0,h] enough? all windows shift equivalent since x ranges over all starts
        if len({r[:h+1] for r in rows})==2*n: return h
    return None
def gaps5(n):
    seen=set()
    for c in combinations(range(1,n),4):
        m=(0,)+c; g=[b-a for a,b in zip(m,m[1:]+(n,))]
        can=min(min(tuple(g[i:]+g[:i]) for i in range(5)),min(tuple(g[::-1][i:]+g[::-1][:i]) for i in range(5)))
        if can in seen: continue
        seen.add(can); yield can
def C(q):
    e=(q+1)//4
    return max(q-1+(q-1)//2+(2*q-1)//3, q-1+q//2+e+(q-e)//2)
def formula(n):
    q=8
    while C(q)<n: q+=1
    return min(n,2*(q-1))
for n in range(8,31):
    best=n
    for g in gaps5(n):
        pos=[0]
        for x in g[:-1]: pos.append(pos[-1]+x)
        h=preset_h_cached=None
        # early exit: only test h below current best/2
        m=set(pos); bits=[1 if i in m else 0 for i in range(n)]
        target=(best-1)//2  # want 2h<best
        ok=False
        while target>0:
            r={tuple(bits[(x+e*t)%n] for t in range(target+1)) for x in range(n) for e in(1,-1)}
            if len(r)==2*n: best=2*target; target-=1
            else: break
    print(n,best,formula(n) if n>=15 else '-', 'BAD' if n>=15 and best!=formula(n) else '')
