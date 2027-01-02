# Independent check of the links. Everything is computed from the four corner words, with groups given as
# permutation groups closed under composition, and shortest closed walks found by breadth first search.
import sys, itertools
from collections import deque
def comp(a,b): return tuple(a[i] for i in b)
def inv(a):
    r=[0]*len(a)
    for i,v in enumerate(a): r[v]=i
    return tuple(r)
def close(gens):
    e=tuple(range(len(gens[0]))); S=[e]; seen={e}
    for s in S:
        for g in gens:
            q=comp(s,g)
            if q not in seen: seen.add(q); S.append(q)
    return S
def girth_through(adj, edges):
    """shortest closed reduced walk through each edge (edge removed, BFS between ends); multigraph with ids"""
    best={}
    for i,(a,b,lab) in enumerate(edges):
        if a==b: best[i]=1; continue
        dist={a:0}; Q=deque([a]); found=None
        while Q and found is None:
            v=Q.popleft()
            if dist[v]>=7: break
            for w,j in adj[v]:
                if j==i: continue
                if w not in dist:
                    dist[w]=dist[v]+1
                    if w==b: found=dist[w]; break
                    Q.append(w)
        best[i]=None if found is None else found+1
    return best
def build(edges):
    adj={}
    for i,(a,b,l) in enumerate(edges):
        adj.setdefault(a,[]).append((b,i)); adj.setdefault(b,[]).append((a,i))
    return adj
def links(G,t,m):
    """G list of permutations, identity first; t lengths; m order of the cyclic groups.
       square g, cyclic corner words: at x: in f1 (end) -> out f1 (start), turn X^(t-1); at U first: f1 -> f2, turn Y^t;
       at z: f2 (end)-> f2(start), turn Z^(t-1); at U second: f2 -> f1, turn Y^-1 g^-1."""
    E1=[(k,(k+t[i]-1)%m,('x',i)) for i in range(len(G)) for k in range(m)]
    EU=[]
    for k in range(m):
        for h in G:
            for i,g in enumerate(G):
                EU.append((('f1',k,h),('f2',(k+t[i])%m,h),('turn',i)))
                # incoming along f2 at (k,h); outgoing f1 at (k,h)*Y^-1 g^-1
                EU.append((('f2',k,h),('f1',(k-1)%m,comp(h,inv(g))),('answer',i)))
    return E1,EU
def report(name,G,t,m):
    E1,EU=links(G,t,m)
    # transitive under left multiplication: enough to take edges that start at 0 / identity, one per label
    def reps(E):
        seen=set(); out=[]
        for i,(a,b,l) in enumerate(E):
            if l not in seen: seen.add(l); out.append(i)
        return out
    r=[]
    for E in (E1,EU):
        adj=build(E); R=reps(E)
        # BFS per representative
        sub={}
        for i in R:
            sub[E[i][2]]=girth_through(adj,[None]*0) if False else None
        out={}
        for i in R:
            a,b,l=E[i]
            if a==b: out[l]=1; continue
            dist={a:0}; Q=deque([a]); f=None
            while Q and f is None:
                v=Q.popleft()
                if dist[v]>=7: break
                for w,j in adj[v]:
                    if j==i or w in dist: continue
                    dist[w]=dist[v]+1
                    if w==b: f=dist[w]; break
                    Q.append(w)
            out[l]=None if f is None else f+1
        r.append(out)
    xs=sorted(set(r[0].values()),key=str)
    turns=sorted(set(v for l,v in r[1].items() if l[0]=='turn'),key=str)
    ans=sorted(set(v for l,v in r[1].items() if l[0]=='answer'),key=str)
    print(name,'order',len(G),'t',t,'m',m,'| shortest walk through corners at X:',xs,'turn:',turns,'answer:',ans,flush=True)
    return xs,turns,ans
def cyc(n): return close([tuple((i+1)%n for i in range(n))])
def sym(n): return close([tuple([1,0]+list(range(2,n))),tuple(list(range(1,n))+[0])]) if n>1 else [(0,)]
def regular(elements,mul):
    idx={g:i for i,g in enumerate(elements)}
    return [tuple(idx[mul(g,h)] for h in elements) for g in elements]
def q8():
    import itertools
    def qm(a,b):
        a1,b1,c1,d1=a; a2,b2,c2,d2=b
        return (a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2)
    e=[(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1)]
    return regular(e,qm)
if __name__=="__main__":
    def L(n): return [0]+[4*3**i for i in range(n-1)]
    def M(t):
        m=2*max(t)+4
        return m
    for name,G in (('trivial',[(0,)]),('C2',cyc(2)),('C3',cyc(3)),('C4',cyc(4)),('S3',sym(3))):
        t=L(len(G)); report(name,G,t,M(t) if len(G)>1 else 4)
    sid=[4*a for a in (0,1,4,9,15,22,32,34)]  # Golomb ruler of 8 marks
    d=[abs(a-b) for a,b in itertools.combinations(sid,2)]
    assert len(set(d))==len(d)
    report('Q8',q8(),sid,2*max(sid)+4)
    report('D4',close([(1,2,3,0),(3,2,1,0)]),sid,2*max(sid)+4)
