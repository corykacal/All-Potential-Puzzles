import itertools, sys
from collections import defaultdict
# a puzzle: (succ: tuple of frozenset, goal: tuple of 0/1, start)
def reach(succ, s):
    seen={s}; st=[s]
    while st:
        v=st.pop()
        for w in succ[v]:
            if w not in seen: seen.add(w); st.append(w)
    return seen
def refine(succ, goal, nodes):
    nodes=list(nodes)
    col={v:int(goal[v]) for v in nodes}; k=len(set(col.values()))
    ren={c:i for i,c in enumerate(sorted(set(col.values())))}
    # keep goal value inside key for canonical order
    key={v:(col[v],) for v in nodes}
    srt=sorted(set(key.values())); m={x:i for i,x in enumerate(srt)}; col={v:m[key[v]] for v in nodes}
    while True:
        key={v:(col[v],tuple(sorted({col[w] for w in succ[v]}))) for v in nodes}
        srt=sorted(set(key.values()))
        m={x:i for i,x in enumerate(srt)}
        col={v:m[key[v]] for v in nodes}
        if len(srt)==k: return col,k
        k=len(srt)
def canon(succ, goal, start):
    nodes=reach(succ,start)
    col,k=refine(succ,goal,nodes)
    s2=[None]*k; g2=[None]*k
    for v in nodes:
        c=col[v]
        if s2[c] is None:
            s2[c]=tuple(sorted({col[w] for w in succ[v]})); g2[c]=int(goal[v])
    return (tuple(s2),tuple(g2),col[start])
def product(a,b):
    sa,ga,ra=a; sb,gb,rb=b; m=len(sb)
    succ=[]; goal=[]
    for i in range(len(sa)):
        for j in range(m):
            succ.append([x*m+j for x in sa[i]]+[i*m+y for y in sb[j]])
            goal.append(ga[i]&gb[j])
    return canon(succ,goal,ra*m+rb)
UNIT=(((),),(1,),0)
def dist(a):
    s,g,r=a; d=0; F={r}; seen={r}
    while F:
        if any(g[v] for v in F): return d
        F={w for v in F for w in s[v]}-seen; seen|=F; d+=1
    return None
