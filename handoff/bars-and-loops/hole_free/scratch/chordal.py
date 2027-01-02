# X=2: is the pieces graph chordal bipartite, simple, for every hole-free D ? Random test + exhaustive small.
import random,sys,itertools
def nb2(p):return((p[0]+1,p[1]),(p[0]-1,p[1]),(p[0],p[1]+1),(p[0],p[1]-1))
def nb8(p):return[(p[0]+a,p[1]+b) for a in(-1,0,1) for b in(-1,0,1) if a or b]
def comps(S,nb=nb2):
    S=set(S);out=[]
    while S:
        s=S.pop();c={s};st=[s]
        while st:
            for q in nb(st.pop()):
                if q in S:S.remove(q);c.add(q);st.append(q)
        out.append(frozenset(c))
    return out
def holefree(D,Y,Z):
    wall={(y,z) for y in range(-1,Y+1) for z in range(-1,Z+1)}-set(D)
    return len(comps(wall,nb8))==1
def fill(D,Y,Z):
    wall={(y,z) for y in range(-1,Y+1) for z in range(-1,Z+1)}-set(D)
    out=[c for c in comps(wall,nb8) if (-1,-1) in c][0]
    return {(y,z) for y in range(Y) for z in range(Z)}-out
def pieces(A0,A1,B0,B1,D):
    P0=comps([(y,z) for y,z in D if y in A0 and z in B0]);P1=comps([(y,z) for y,z in D if y in A1 and z in B1])
    E={}
    for i,u in enumerate(P0):
        for j,v in enumerate(P1):
            w=u&v
            if w: E[i,j]=len(comps(w))
    return P0,P1,E
def chordless(E,n0,n1):
    # search an induced cycle of length>=6 in bipartite graph
    adj={}
    for i,j in E: adj.setdefault(('a',i),set()).add(('b',j));adj.setdefault(('b',j),set()).add(('a',i))
    # chordal bipartite elimination: repeatedly remove a bisimplicial edge/weakly simplicial vertex; use definition by DFS for small graphs
    V=list(adj)
    def dfs(path,forb):
        last=path[-1]
        for w in adj[last]:
            if w in forb or w in path: continue
            # w adjacent to earlier ones?
            hit=[k for k,u in enumerate(path[:-1]) if w in adj[u]]
            if not hit: 
                r=dfs(path+[w],forb)
                if r:return r
            elif hit==[0] and len(path)+1>=6: return path+[w]
        return None
    for k,v in enumerate(V):
        r=dfs([v],set(V[:k]))
        if r:return r
    return None
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    T=int(sys.argv[2]) if len(sys.argv)>2 else 3000
    best=0
    for t in range(T):
        Y,Z=rng.randint(3,9),rng.randint(3,9)
        pr=rng.choice([.5,.7,.85,.95])
        D={(y,z) for y in range(Y) for z in range(Z) if rng.random()<pr}
        D=fill(D,Y,Z)
        # largest component
        if not D: continue
        pa=rng.choice([.5,.7,.85]);pb=rng.choice([.5,.7,.85])
        A0={y for y in range(Y) if rng.random()<pa};A1={y for y in range(Y) if rng.random()<pa}
        B0={z for z in range(Z) if rng.random()<pb};B1={z for z in range(Z) if rng.random()<pb}
        P0,P1,E=pieces(A0,A1,B0,B1,D)
        assert all(v==1 for v in E.values()),('double',A0,A1,B0,B1,D)
        r=chordless(E,len(P0),len(P1))
        b1=len(E)-len(P0)-len(P1)+ (lambda adj:0)(0)
        best=max(best,len(E))
        if r: print('CHORDLESS',Y,Z,A0,A1,B0,B1,sorted(D),r);break
    else: print('no chordless cycle >=6 in',T,'random triples, max edges',best)
