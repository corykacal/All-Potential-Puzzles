# one hidden part per switch (regions and walls) plus one further hidden part on a graph
import sys,time,random
from itertools import combinations
def pieces(items,near):
    left=set(items); out=[]
    for v in sorted(left):
        if v in left:
            seen={v}; todo=[v]
            while todo:
                u=todo.pop()
                for w in near(u):
                    if w in left and w not in seen: seen.add(w); todo.append(w)
            out.append(seen); left-=seen
    return out
def partitions(items,clash):
    if not items: yield []; return
    x=items[0]
    for p in partitions(items[1:],clash):
        for k in range(len(p)):
            if all((x,y) not in clash for y in p[k]): yield p[:k]+[[x]+p[k]]+p[k+1:]
        yield [[x]]+p
def serve(n,R,tries=1500):
    R=set(R)
    clash=set()
    for v in R:
        for i in range(n):
            for j in range(n):
                if i!=j and {v^1<<i,v^1<<j,v^1<<i^1<<j}<=R: clash.add((i,j))
    last=None
    for p in sorted(partitions(list(range(n)),clash),key=len):
        s,why=serve1(n,R,p,tries)
        if s: return (p,)+s,'ok'
        last=why
    return None,last
def serve1(n,R,fams,tries=40,rng=random.Random(3),limit=6000):
    star={}; nxt=0; who=[]; F=len(fams)
    at=[None]*F; wl=[None]*n
    fam_of={i:k for k,f in enumerate(fams) for i in f}
    for k,f in enumerate(fams):
        regs=pieces(R,lambda v:(v^1<<j for j in range(n) if j not in f and v^1<<j in R))
        at[k]={}; first=nxt
        for r in regs:
            p=1<<nxt; nxt+=1; star[p]=p
            for v in r: at[k][v]=p
        for i in f:
            b=1<<i; wl[i]={}
            for w in pieces([v for v in R if v^b in R],lambda v:(v^1<<j for j in range(n))):
                p=1<<nxt; nxt+=1; star[p]=p
                for v in w: wl[i][v]=p; star[at[k][v]]|=p
        who.append(((1<<nxt)-1)^((1<<first)-1))
    cubes=[]
    for v in R:
        up=[i for i in range(n) if not v>>i&1 and v^1<<i in R]
        todo=[((),(v,),0)]
        while todo:
            dirs,cs,k=todo.pop()
            cubes.append((dirs,cs))
            for q in range(k,len(up)):
                new=tuple(c^1<<up[q] for c in cs)
                if all(c in R for c in new): todo.append((dirs+(up[q],),cs+new,q+1))
    tc=[]
    for dirs,cs in cubes:
        m=0
        for k,f in enumerate(fams):
            d=[i for i in f if i in dirs]
            m|= wl[d[0]][cs[0]] if d else at[k][cs[0]]
        tc.append(m)
    good=set(tc); meet={}
    for m in tc:
        x=m
        while x:
            p=x&-x; x^=p; meet[p]=meet.get(p,0)|m
    tuples=[(0,(1<<nxt)-1)]
    for i in range(F):
        new=[]
        for m,ok in tuples:
            x=ok&who[i]
            while x:
                p=x&-x; x^=p
                new.append((m|p,ok&(meet.get(p,0)|(who[i]&p))))
        tuples=new
    bad=[m for m,_ in tuples if m not in good]
    full=(1<<nxt)-1; seen={full}; todo=[full]; boxes=[]
    while todo:
        b=todo.pop()
        t=next((t for t in bad if t&~b==0),None)
        if t is None: boxes.append(b); continue
        if len(seen)>limit: return None,'many'
        for i in range(F):
            p=t&who[i]; c=b&~star[p]
            if c&who[i] and c not in seen: seen.add(c); todo.append(c)
    bags=sorted({sum(1<<k for k,m in enumerate(tc) if m&~b==0) for b in boxes}-{0},key=lambda x:-bin(x).count('1'))
    mx=[]
    for b in bags:
        if not any(b&~c==0 for c in mx): mx.append(b)
    K=len(cubes); allm=mx
    for t in range(tries):
        mx=list(allm)
        if t:
            rng.shuffle(mx)
            for b in list(mx):
                if t%3==1 or rng.random()<.5:
                    o=0
                    for c in mx:
                        if c is not b: o|=c
                    if b&~o==0: mx.remove(b)
        k=len(mx)
        prs=[(bin(mx[i]&mx[j]).count('1'),i,j) for i,j in combinations(range(k),2) if mx[i]&mx[j]]
        order=sorted(prs,key=lambda p:(-p[0],rng.random())) if t else sorted(prs,key=lambda p:-p[0])
        comp=[{i:i for i in range(k) if mx[i]>>c&1} for c in range(K)]; E=[]; left=sum(len(d)-1 for d in comp)
        for w,i,j in order:
            I=mx[i]&mx[j]; cs=[c for c in range(K) if I>>c&1]
            if all(comp[c][i]!=comp[c][j] for c in cs):
                E.append((i,j)); left-=len(cs)
                for c in cs:
                    d=comp[c]; a,b=d[i],d[j]
                    for x in d:
                        if d[x]==b: d[x]=a
        if left==0: return (k,E,len(bad)),'ok'
    return None,'greedy %d'%k
if __name__=='__main__':
    from collections import Counter
    t0=time.time(); C=Counter(); bad=[]
    L=[int(x) for x in open(sys.argv[1])]; a,b=int(sys.argv[2]),int(sys.argv[3])
    for r in L[a:b]:
        if time.time()-t0>52: print('stopped'); break
        s,why=serve(5,[v for v in range(32) if r>>v&1]); C[why]+=1
        if s is None: bad.append(r)
    print(C,len(bad),round(time.time()-t0,1)); open('bad_%s_%d.txt'%(sys.argv[1][:5],a),'w').write('\n'.join(map(str,bad)))
