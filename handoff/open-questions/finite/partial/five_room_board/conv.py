"""Take a contact board (rules A,B,R), rebuild the legal graph, and find a full reading by K_n:
stations trees, corridors nonempty trees, by brute force on the reduced graph. Independent of the SAT labels."""
import itertools, sys
def poses(A,B,R):
    W,H=len(A),len(B)
    return {(x,y,k) for x in range(W) for y in range(H) for k in range(3) if R[y][x]=='.' and k in A[x] and k in B[y]}
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def graph(S): return {p:[q for d in D if (q:=(p[0]+d[0],p[1]+d[1],p[2]+d[2])) in S] for p in S}
def squares(S):
    c=0
    for p in S:
        for i,j in ((0,1),(0,2),(1,2)):
            a=list(p);a[i]+=1;b=list(p);b[j]+=1;q=list(a);q[j]+=1
            c+=tuple(a) in S and tuple(b) in S and tuple(q) in S
    return c
def components(V,G):
    V=set(V);out=[]
    while V:
        st=[V.pop()];C=set(st)
        while st:
            for q in G[st.pop()]:
                if q in V: V.remove(q);C.add(q);st.append(q)
        out.append(C)
    return out
def core(G):
    """prune dead ends; return branch points, chains (list of pose paths between branch points)"""
    G={p:set(q) for p,q in G.items()}
    st=[p for p in G if len(G[p])<2]
    while st:
        p=st.pop()
        if p not in G or len(G[p])>1: continue
        for q in G.pop(p): G[q].discard(p); st.append(q)
    br=[p for p in G if len(G[p])>2]; ch=[]
    for b in br:
        for q in G[b]:
            path=[b,q]
            while len(G[path[-1]])==2: path.append(next(r for r in G[path[-1]] if r!=path[-2]))
            if (path[0],path[1])<(path[-1],path[-2]): ch.append(path)
    return br,ch
def reading(S,n,edges):
    """choose the chains that are corridors (each must have an inner pose); contract the others; want the graph"""
    G=graph(S)
    if len(components(S,G))!=1: return None
    br,ch=core(G); m=len(edges)
    if len(ch)-len(br)!=m-n: return None
    long_=[c for c in ch if len(c)>2]; short=[c for c in ch if len(c)==2]
    want=sorted(map(tuple,edges))
    for pick in itertools.combinations(range(len(long_)),m):
        rest=short+[c for i,c in enumerate(long_) if i not in pick]
        root={b:b for b in br}
        def top(b):
            while root[b]!=b: b=root[b]
            return b
        ok=True
        for c in rest:
            a,b=top(c[0]),top(c[-1])
            if a==b: ok=False;break
            root[a]=b
        if not ok: continue
        names=sorted({top(b) for b in br})
        if len(names)!=n: continue
        es=[tuple(sorted((names.index(top(long_[i][0])),names.index(top(long_[i][-1]))))) for i in pick]
        if len(set(es))==m and n*(n-1)//2==m:
            # full labels: the corridor is the first inner pose of the chain with what hangs on it
            lab={}
            cut={long_[i][1]:e for i,e in zip(pick,es)}
            far={}
            for i,e in zip(pick,es): far[long_[i][1]]={long_[i][0],long_[i][2]}
            core_pts={b for b in br}|{p for c in ch for p in c}
            V=set(S)-set(cut)
            comp=components(V,G)
            for C in comp:
                t={top(b) for b in C if b in root}
                if t: 
                    assert len(t)==1
                    for p in C: lab[p]=(names.index(t.pop()),) if False else None
                    k=names.index(top(next(b for b in C if b in root)))
                    for p in C: lab[p]=(k,)
                else:   # dead branch hanging on one corridor pose
                    e={cut[q] for p in C for q in G[p] if q in cut}
                    assert len(e)==1; e=e.pop()
                    for p in C: lab[p]=e
            lab.update(cut); return lab
    return None
def verify(S,lab,n,edges):
    """check the definition of a sharp reading, pose by pose"""
    G=graph(S); assert set(lab)==S and squares(S)==0
    P={}
    for p,s in lab.items(): P.setdefault(s,set()).add(p)
    assert set(P)=={(i,) for i in range(n)}|set(edges)
    for s,V in P.items():
        assert len(components(V,G))==1 and sum(q in V for p in V for q in G[p])==2*(len(V)-1)
    cross={}
    for p in S:
        for q in G[p]:
            a,b=lab[p],lab[q]
            if a!=b and len(a)==2:
                assert len(b)==1 and b[0] in a; cross[a,b]=cross.get((a,b),0)+1
            elif a!=b: assert len(b)==2 and a[0] in b
    assert set(cross)=={(e,(v,)) for e in edges for v in e} and set(cross.values())=={1}
    return True
def parse(t):
    L=[l for l in t.splitlines() if l.strip()]
    i=next(i for i,l in enumerate(L) if l.startswith('cols'))
    A=[set(map(int,a)) for a in L[i].split()[1:]]; rows=[l.split()[:2] for l in L[i+1:]]
    return A,[set(map(int,r[1])) for r in rows][::-1],[r[0] for r in rows][::-1]
if __name__=='__main__':
    A,B,R=parse(open(sys.argv[1]).read()); n=int(sys.argv[2]); E=list(itertools.combinations(range(n),2))
    S=poses(A,B,R); print('poses',len(S),'squares',squares(S))
    lab=reading(S,n,E); print('reading',bool(lab))
    if lab:
        print(verify(S,lab,n,E))
        W,H=len(A),len(B)
        for y in reversed(range(H)):
            print(R[y],''.join(map(str,sorted(B[y]))).ljust(3),'  ','   '.join(' '.join(''.join(map(str,lab.get((x,y,k),'-'))).rjust(2) for x in range(W)) for k in range(3)))
