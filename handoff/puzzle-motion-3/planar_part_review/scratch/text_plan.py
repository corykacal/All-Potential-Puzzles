# A plan built from the words of the proof of Theorem 1, not from the program of the note.
import sys, random, time
from itertools import product, permutations
sys.path.insert(0,'/home/user/swarm/planar_part_review/lab')
from three_rooms_check import smith, rank
def rect(x0,y0,x1,y1): return {(x,y) for x in range(x0,x1) for y in range(y0,y1)}   # unit squares
def points(Q): return {(x+a,y+b) for x,y in Q for a in(0,1) for b in(0,1)}
def outline(Q):
    return {p for p in points(Q) if not all((p[0]-a,p[1]-b) in Q for a in(0,1) for b in(0,1))}
def plan(s,words):
    K=sum(max(1,len(w)) for w in words); N=max(1,2*K+2) if words else 1
    X=lambda k:4*k+4; Y=lambda i:4*(s-i)+2; bus=Y(1)+3 if s else 1
    W,H=4*N+3,bus+4
    rooms={(X(k),Y(i)) for i in range(1,s+1) for k in range(N)}
    fam=([],[],[])
    for i in range(1,s+1):
        for k in range(N-1): fam[k%2].append(rect(X(k)-1,Y(i)-1,X(k+1)+1,Y(i)+1))
    k=0
    for w in words:
        if not w:
            k+=1; L=X(2*k)-3; fam[2].append(rect(L,bus,L+2,bus+2)); continue
        Q=set(); first=X(2*(k+1))-3
        for c in w:
            k+=1; L=X(2*k)-3                      # gap 2k is the lane L..L+2
            i=abs(c); Q|=rect(L,Y(i)-1,L+2,bus+2)
            r=X(2*k) if c>0 else X(2*k-1)
            Q|=rect(r-1,Y(i)-1,r+1,Y(i)+1)
        Q|=rect(first,bus,L+2,bus+2); fam[2].append(Q)
    L=sum(map(len,words)); t=len(words)
    assert W<=8*(L+t)+11 and H==4*s+5,(W,H)
    return W,H,rooms,fam
def check(W,H,rooms,fam):
    board=set(product(range(W),range(H)))
    for x,y in rooms:
        assert 0<x<W-1 and 0<y<H-1 and not any((x+a,y+b) in rooms for a in(-1,0,1) for b in(-1,0,1) if a or b)
    for f in fam:
        used={}
        for n,Q in enumerate(f):
            A,O=points(Q),outline(Q); assert A<=board and not O&rooms
            for p in A:
                for a in(-1,0,1):
                    for b in(-1,0,1): assert used.get((p[0]+a,p[1]+b),n)==n
            for p in A: used[p]=n
            E=[(p,q) for p in A for q in((p[0]+1,p[1]),(p[0],p[1]+1)) if q in A]
            S=[p for p in A if {(p[0]+1,p[1]),(p[0],p[1]+1),(p[0]+1,p[1]+1)}<=A]
            assert set(S)==Q and len(A)-len(E)+len(S)==1             # grid sees the disc
            def boundary_edge(p,q):
                side=[(p[0],p[1]),(p[0],p[1]-1)] if p[1]==q[1] else [(p[0],p[1]),(p[0]-1,p[1])]
                return sum(z in Q for z in side)==1
            for p,q in E: assert boundary_edge(p,q)==(p in O and q in O)
            assert not any({p,(p[0]+1,p[1]),(p[0],p[1]+1),(p[0]+1,p[1]+1)}<=O for p in S)
            deg={}
            for p,q in E:
                if p in O and q in O: deg[p]=deg.get(p,0)+1; deg[q]=deg.get(q,0)+1
            assert set(deg.values())=={2} and set(deg)==O
            st=[next(iter(O))]; seen=set(st)
            while st:
                p=st.pop()
                for q in((p[0]+1,p[1]),(p[0]-1,p[1]),(p[0],p[1]+1),(p[0],p[1]-1)):
                    if q in O and q not in seen: seen.add(q); st.append(q)
            assert seen==O
def space(W,H,rooms,fam):
    board=set(product(range(W),range(H)))
    allow={'h':board-rooms}
    for a,f in enumerate(fam):
        allow[a,1]=set().union(*map(outline,f)) if f else set()
        allow[a,2]=set().union(*map(points,f)) if f else set()
    vert=[(p,c) for c in allow for p in allow[c]]
    edges,sq=[],[]
    for c,A in allow.items():
        for (x,y) in A:
            r,u,d=(x+1,y),(x,y+1),(x+1,y+1)
            if r in A: edges.append((((x,y),c),(r,c)))
            if u in A: edges.append((((x,y),c),(u,c)))
            if r in A and u in A and d in A: sq.append((((x,y),c),(r,c),(d,c),(u,c)))
    for a in range(3):
        for c,d in(('h',(a,1)),((a,1),(a,2))):
            B=allow[c]&allow[d]
            for (x,y) in B:
                edges.append((((x,y),c),((x,y),d)))
                for q in((x+1,y),(x,y+1)):
                    if q in B: sq.append((((x,y),c),(q,c),(q,d),((x,y),d)))
    return vert,edges,sq
S3=list(permutations(range(3))); mul=lambda a,b:tuple(b[i] for i in a)
def inv(a):
    r=[0]*3
    for i,v in enumerate(a): r[v]=i
    return tuple(r)
ID=(0,1,2)
def homs_space(vert,edges,sq):
    idx={}
    for n,(p,q) in enumerate(edges): idx[p,q]=(n,1); idx[q,p]=(n,-1)
    near={v:[] for v in vert}
    for p,q in edges: near[p].append(q); near[q].append(p)
    val=[None]*len(edges); st=[vert[0]]; seen={vert[0]}
    while st:
        p=st.pop()
        for q in near[p]:
            if q not in seen: seen.add(q); st.append(q); val[idx[p,q][0]]=ID
    assert len(seen)==len(vert)
    rel=[[idx[a,b] for a,b in zip(s,s[1:]+s[:1])] for s in sq]
    at=[[] for _ in edges]
    for r,w in enumerate(rel):
        for n,_ in w: at[n].append(r)
    def propagate(val,work):
        work=list(work)
        while work:
            r=work.pop(); w=rel[r]; un=[k for k,(n,_) in enumerate(w) if val[n] is None]
            if len(un)>1: continue
            if not un:
                x=ID
                for n,e in w: x=mul(x,val[n] if e>0 else inv(val[n]))
                if x!=ID: return False
                continue
            k=un[0]; x=ID
            for n,e in w[k+1:]+w[:k]: x=mul(x,val[n] if e>0 else inv(val[n]))
            n,e=w[k]; val[n]=inv(x) if e>0 else x; work+=at[n]
        return True
    def count(val,work):
        if not propagate(val,work): return 0
        n=next((n for n,v in enumerate(val) if v is None),None)
        if n is None: return 1
        t=0
        for g in S3:
            v=list(val); v[n]=g; t+=count(v,at[n])
        return t
    return count(val,range(len(rel)))
def homs_pres(s,words):
    t=0
    for im in product(S3,repeat=s):
        ok=True
        for w in words:
            x=ID
            for c in w: x=mul(x,im[c-1] if c>0 else inv(im[-c-1]))
            ok&=x==ID
        t+=ok
    return t
def H(vert,edges,sq):
    pt={v:n for n,v in enumerate(vert)}; ed={}
    for n,(p,q) in enumerate(edges): ed[p,q]=(n,1); ed[q,p]=(n,-1)
    d1=[{pt[q]:1,pt[p]:-1} for p,q in edges]; d2=[]
    for s in sq:
        r={}
        for a,b in zip(s,s[1:]+s[:1]):
            n,e=ed[a,b]; r[n]=r.get(n,0)+e
        d2.append(r)
    D=smith(d2); r1=rank(d1,3)
    return len(vert)-r1,(len(edges)-r1-len(D),[v for v in D if v>1]),len(sq)-len(D)
def H_pres(s,words):
    rows=[]
    for w in words:
        r={}
        for c in w: r[abs(c)]=r.get(abs(c),0)+(1 if c>0 else -1)
        rows.append({k:v for k,v in r.items() if v})
    D=smith([r for r in rows if r])
    return 1,(s-len(D),[v for v in D if v>1]),len(words)-len(D)
T0=time.time()
if __name__=="__main__":
    ex=[(0,[]),(0,[[]]),(0,[[],[]]),(1,[]),(1,[[]]),(1,[[1,1]]),(1,[[-1,-1]]),(1,[[1,1,-1]]),(1,[[1,-1]]),(1,[[1,1,1],[1,1]]),(2,[[1,2,-1,-2]]),(2,[[1,2,1,-2]]),(2,[[-1,2],[],[2,1]]),(2,[[2,1,1,-2,-1,-1,-1]]),(3,[[1,2,3],[-3,2]])]
    rng=random.Random(11)
    for _ in range(6):
        s=rng.randint(1,3); ex.append((s,[[rng.choice((1,-1))*rng.randint(1,s) for _ in range(rng.randint(0,4))] for _ in range(rng.randint(1,2))]))
    for s,w in ex:
        t0=time.time()
        P=plan(s,w); check(*P); sp=space(*P); a,b=H(*sp),H_pres(s,w); assert a==b,(s,w,a,b)
        h,g=homs_space(*sp),homs_pres(s,w); assert h==g,(s,w,h,g)
        print(s,w,len(sp[0]),"poses",a,"homs to S3",h,round(time.time()-t0,2))
        if time.time()-T0>45: break
