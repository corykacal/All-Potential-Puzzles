import itertools,sys,time,random
def cycles_basis(n,edges):
    # spanning tree fundamental cycles as bitmasks
    parent={0:None}; order=[0]
    adj={v:[] for v in range(n)}
    for k,(a,b) in enumerate(edges): adj[a].append((b,k)); adj[b].append((a,k))
    for v in order:
        for w,k in adj[v]:
            if w not in parent: parent[w]=(v,k); order.append(w)
    tree={p[1] for p in parent.values() if p}
    def path(v):
        m=0
        while parent[v]: m^=1<<parent[v][1]; v=parent[v][0]
        return m
    return [ (1<<k)^path(a)^path(b) for k,(a,b) in enumerate(edges) if k not in tree]
def surfaces(G1,G2,limit=None,seed=0):
    n1,E1=G1; n2,E2=G2
    B1=cycles_basis(n1,E1); B2=cycles_basis(n2,E2)
    d1,d2=len(B1),len(B2)
    rng=random.Random(seed)
    total=1<<(d1*d2)
    it=range(1,total) if limit is None else (rng.randrange(1,total) for _ in range(limit))
    inc1=[[k for k,e in enumerate(E1) if v in e] for v in range(n1)]
    inc2=[[k for k,e in enumerate(E2) if v in e] for v in range(n2)]
    for t in it:
        rows=[0]*len(E1)
        for i in range(d1):
            c=0
            for j in range(d2):
                if t>>(i*d2+j)&1: c^=B2[j]
            if c:
                for k in range(len(E1)):
                    if B1[i]>>k&1: rows[k]^=c
        # rows[k] = set of edges f with e_k x f in M
        ok=True
        V=0
        for x in range(n1):
            if not ok: break
            for y in range(n2):
                link={}
                for e in inc1[x]:
                    for f in inc2[y]:
                        if rows[e]>>f&1:
                            link.setdefault(('a',e),[]).append(('b',f)); link.setdefault(('b',f),[]).append(('a',e))
                if not link: continue
                V+=1
                if any(len(v)!=2 for v in link.values()): ok=False;break
                s=next(iter(link)); seen={s}; st=[s]
                while st:
                    for w in link[st.pop()]:
                        if w not in seen: seen.add(w); st.append(w)
                if len(seen)!=len(link): ok=False;break
        if not ok: continue
        sq=[(e,f) for e in range(len(E1)) for f in range(len(E2)) if rows[e]>>f&1]
        ed={('h',e,y) for e,f in sq for y in E2[f]}|{('v',x,f) for e,f in sq for x in E1[e]}
        chi=V-len(ed)+len(sq)
        # orientation: sign for each square
        sign={}; comp=0; orient=True
        by={}
        for e,f in sq:
            a,b=E1[e]; c,d=E2[f]
            # boundary of e x f : e x d - e x c ... signs
            for key,s in ((('h',e,d),-1),(('h',e,c),1),(('v',b,f),1),(('v',a,f),-1)):
                by.setdefault(key,[]).append(((e,f),s))
        nb={q:[] for q in sq}
        for key,l in by.items():
            (q,s),(r,u)=l
            nb[q].append((r,-s*u)); nb[r].append((q,-s*u))
        for q in sq:
            if q in sign: continue
            comp+=1; sign[q]=1; st=[q]
            while st:
                z=st.pop()
                for r,s in nb[z]:
                    if r not in sign: sign[r]=sign[z]*s; st.append(r)
                    elif sign[r]!=sign[z]*s: orient=False
        yield comp,chi,orient,V,len(sq),sq
K4=(4,list(itertools.combinations(range(4),2)))
K33=(6,[(i,j) for i in range(3) for j in range(3,6)])
K5=(5,list(itertools.combinations(range(5),2)))
prism=(6,[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)])
for name,A,B,lim in (('K4K4',K4,K4,None),('K4K33',K4,K33,None),('K33K33',K33,K33,20000),('K4K5',K4,K5,8000),('K5K5',K5,K5,20000)):
    t=time.time(); best={}
    for comp,chi,o,V,F,sq in surfaces(A,B,lim):
        if comp==1:
            k=(chi,o)
            if k not in best or F<best[k][1]: best[k]=(V,F,sq)
    print(name,round(time.time()-t,1),{k:(v[0],v[1]) for k,v in sorted(best.items())},flush=True)
    for k,v in best.items():
        if k in ((-4,False),(-2,True)): print('   ',k,v[2])
