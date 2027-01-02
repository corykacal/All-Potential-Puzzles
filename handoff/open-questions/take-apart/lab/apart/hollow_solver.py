"""Level of an assembly of cube parts by breadth-first search over moves of groups."""
from itertools import combinations
AX=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def sets(parts): return [frozenset(p) for p in parts]
def boxes(parts):
    return [tuple((min(c[i] for c in p),max(c[i] for c in p)) for i in range(3)) for p in parts]
class Pair:
    def __init__(s,P,Q):
        s.P=P;s.Q=Q;s.memo={}
    def ok(s,d):
        r=s.memo.get(d)
        if r is None:
            r=all((x+d[0],y+d[1],z+d[2]) not in s.Q for x,y,z in s.P) if len(s.P)<=len(s.Q) else all((x-d[0],y-d[1],z-d[2]) not in s.P for x,y,z in s.Q)
            s.memo[d]=r
        return r
def level(parts,limit=10**6):
    """(moves until the first group is off, group) or (None, number of states)."""
    parts=sets(parts);n=len(parts);bb=boxes(parts)
    pr={(i,j):Pair(parts[i],parts[j]) for i in range(n) for j in range(i+1,n)}
    groups=[frozenset(c) for k in range(1,n) for c in combinations(range(n),k)]
    def sep(st,S):
        for a in range(3):
            lo=min(st[i][a]+bb[i][a][0] for i in S);hi=max(st[i][a]+bb[i][a][1] for i in S)
            T=[i for i in range(n) if i not in S]
            lo2=min(st[i][a]+bb[i][a][0] for i in T);hi2=max(st[i][a]+bb[i][a][1] for i in T)
            if lo>hi2 or lo2>hi: return True
        return False
    def norm(st):
        o=st[0];return tuple((a-o[0],b-o[1],c-o[2]) for a,b,c in st)
    start=tuple((0,0,0) for _ in parts)
    seen={start};front=[start];k=0
    for S in groups:
        if sep(start,S): return 0,S,1
    while front:
        k+=1;new=[]
        for st in front:
            for S in groups:
                if 0 in S: continue   # the other half moves the other way
                for e in AX:
                    cur=list(st)
                    while True:
                        for i in S: cur[i]=(cur[i][0]+e[0],cur[i][1]+e[1],cur[i][2]+e[2])
                        good=True
                        for i in S:
                            for j in range(n):
                                if j in S: continue
                                a,b=(i,j) if i<j else (j,i)
                                d=tuple(cur[a][t]-cur[b][t] for t in range(3))
                                if not pr[a,b].ok(d): good=False;break
                            if not good: break
                        if not good: break
                        if sep(cur,S): return k,S,len(seen)
                        t=norm(cur)
                        if t not in seen:
                            seen.add(t);new.append(t)
                            if len(seen)>limit: return None,'limit',len(seen)
        front=new
    return None,'locked',len(seen)
def connected(p):
    p=set(p);s=[next(iter(p))];seen=set(s)
    while s:
        x,y,z=s.pop()
        for a,b,c in AX:
            q=(x+a,y+b,z+c)
            if q in p and q not in seen: seen.add(q);s.append(q)
    return len(seen)==len(p)
