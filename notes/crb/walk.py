# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""neutral walk: fewer rules (then literals) while the box still plays the puzzle"""
import random,time
from collections import deque
def plays(rules,n,graph,old):
    """reading dict or None; old = preferred reading"""
    L=[s for s in range(1<<n) if all(any((s>>i&1)==v for i,v in r) for r in rules)]
    S=set(L); rd={s:old[s] for s in L if s in old}
    if not rd: return None
    todo=deque(s for s in L if s not in rd and any(s^(1<<i) in rd for i in range(n)))
    left=len(L)-len(rd); guard=0
    while left:
        if not todo: return None
        s=todo.popleft()
        if s in rd: continue
        nb=[rd[s^(1<<i)] for i in range(n) if s^(1<<i) in rd]
        for p in dict.fromkeys(nb):
            if all(q==p or q in graph[p] for q in nb): break
        else: return None
        rd[s]=p; left-=1
        todo.extend(s^(1<<i) for i in range(n) if s^(1<<i) in S and s^(1<<i) not in rd)
    cls=0;seen=set();mv=set()
    for s in L:
        for i in range(n):
            t=s^(1<<i)
            if t in rd and rd[t]!=rd[s]:
                if rd[t] not in graph[rd[s]]: return None
                mv.add((rd[s],rd[t]))
        if s in seen: continue
        cls+=1
        if cls>len(graph): return None
        st=[s];seen.add(s)
        while st:
            a=st.pop()
            for i in range(n):
                b=a^(1<<i)
                if b in rd and b not in seen and rd[b]==rd[a]: seen.add(b); st.append(b)
    if cls!=len(graph) or len(set(rd.values()))!=len(graph): return None
    if len(mv)!=sum(map(len,graph.values())): return None
    return rd
def walk(rules,n,graph,read,T,seed,cost=lambda r:(len(r),)):
    rnd=random.Random(seed); cur=[tuple(sorted(r)) for r in rules]; rd=plays(cur,n,graph,read); assert rd
    best=cur; t0=time.time(); tries=acc=0
    while time.time()-t0<T:
        tries+=1; new=list(cur)
        for _ in range(rnd.choice((1,1,1,2,2,3))):
            u=rnd.random()
            if u<.2 and len(new)>1: new.pop(rnd.randrange(len(new)))
            elif u<.3 and len(new)<len(best)+1:
                I=rnd.sample(range(n),rnd.choice((2,3,3))); new.append(tuple(sorted((i,rnd.randrange(2)) for i in I)))
            else:
                k=rnd.randrange(len(new)); r=dict(new[k]); v=rnd.random()
                if v<.35 and len(r)>1: r.pop(rnd.choice(list(r)))
                elif v<.7 and len(r)<3: r.setdefault(rnd.randrange(n),rnd.randrange(2))
                else:
                    if len(r)>1: r.pop(rnd.choice(list(r)))
                    r.setdefault(rnd.randrange(n),rnd.randrange(2))
                new[k]=tuple(sorted(r.items()))
        new=list(dict.fromkeys(new))
        if len(new)>len(best)+1: continue
        x=plays(new,n,graph,rd)
        if x is None: continue
        acc+=1; cur,rd=new,x
        if cost(new)<cost(best): best=new; bestrd=x
    return best,tries,acc
