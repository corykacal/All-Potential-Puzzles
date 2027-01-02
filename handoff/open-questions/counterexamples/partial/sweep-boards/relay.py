import random,math,itertools
random.seed(1)
SM=3/math.sqrt(2)
rot=lambda p:(-p[1],p[0])
def board(M,X):
    L=M+6;n=L+M-1
    core=["AABBC","DDEEC","FF.GG","HHIIJ","KKLLJ"];P={}
    for r,l in enumerate(core):
        for c,ch in enumerate(l):
            if ch!='.': P.setdefault(ch,[]).append((c-2,2-r))
    fixed=[(a[0]+b[0],a[1]+b[1]) for a,b in P.values()]
    for j in range(3,n+1):
        ring=[(j,y) for y in range(0,j+1)]+[(x,j) for x in range(j-1,-j-1,-1)]+[(-j,y) for y in range(j-1,-j-1,-1)]+[(x,-j) for x in range(-j+1,j+1)]+[(j,y) for y in range(-j+1,0)]
        assert len(ring)==8*j
        for i in range(1,8*j,2):
            a,b=ring[i],ring[(i+1)%(8*j)];fixed.append((a[0]+b[0],a[1]+b[1]))
    F=set(fixed);gates=set();blocks=[]
    for d in range(4):
        def R(p):
            for _ in range(d):p=rot(p)
            return p
        B=[];s=1
        while s<=M:
            if s in X[d]:
                j=L+s-1
                for y in(2*j,2*j+2): F.remove(R((5,y)))
                g=[R((4,2*j+1)),R((6,2*j+1))];F|=set(g);gates|=set(g);B.append((s,2));s+=2
            else: B.append((s,1));s+=1
        blocks.append(B)
    return n,L,F,gates,blocks
def segd(p,a,b):
    vx,vy=b[0]-a[0],b[1]-a[1];t=max(0,min(1,((p[0]-a[0])*vx+(p[1]-a[1])*vy)/(vx*vx+vy*vy)));return math.hypot(p[0]-a[0]-t*vx,p[1]-a[1]-t*vy)
def matchings(M):
    def g(s):
        if s>M-1: yield ();return
        yield from g(s+1)
        for r in g(s+2): yield (s,)+r
    return list(g(1))
c=0;worst=9
for M in range(1,7):
    Ms=matchings(M)
    for _ in range(40):
        X=[random.choice(Ms) for _ in range(4)];n,L,F,G,BL=board(M,X)
        assert len(F)==((2*n+1)**2-1)//2
        for A in [s for r in range(5) for s in itertools.combinations(range(4),r)]:
            mm=max([0]+[len(X[d]) for d in A]);r=n-mm;c+=1
            # breach
            cells=lambda k:[p for p in F if abs(p[0]-2*k)+abs(p[1]-2*k)==1]
            if A and mm>0:
                d=max(A,key=lambda d:len(X[d]))
                def R(p,d=d):
                    for _ in range(d):p=rot(p)
                    return p
                dl=set()
                inv=(4-d)%4
                Q=F
                # posts incident to rotated cells k=1..3
                for k in(1,2,3):
                    x,y=R((2*k,2*k));dl|={p for p in Q if abs(p[0]-x)+abs(p[1]-y)==1}
                for j in range(4,L): dl.add(R((5,2*j)))
                for s,l in BL[d]: dl.add(R((5,2*(L+s-1))) if l==1 else R((6,2*(L+s-1)+1)))
                path=[(0,0),(6,6),(5,6),(5,10),(6.5,10),(6.5,2*n+9)];path=[R(p) for p in path]
            else:
                dl=set()
                for k in range(1,n+1): dl|=set(cells(k))
                path=[(0,0),(2*n+9,2*n+9)]
            assert dl<=F
            if set(dl)&(G-{g for d in A for g in ()} ) and not A: print('deleted gate')
            if len(dl)!=r: print('RELAY count',M,X,A,len(dl),r)
            w=min(segd(p,a,b) for p in F-dl for a,b in zip(path,path[1:]));worst=min(worst,w)
            if w<SM-1e-9: print('RELAY clearance',M,X,A,w)
            # barriers
            prot={p for p in G if not any(p in {(lambda q:q)(p)} and side==d for d in A for side in [None])}
            used=set();bars=[]
            q=M-mm
            def R2(p,d):
                for _ in range(d):p=rot(p)
                return p
            remov=set(F)
            for d in range(4):
                if d not in A:
                    for s in X[d]: remov-={R2((4,2*(L+s-1)+1),d),R2((6,2*(L+s-1)+1),d)}
            for s in range(q):
                j=L+s;us=5-4*(s+1);vs=5+4*(s+1);poly=[]
                for d in range(4):
                    row=[(x,2*j) for x in range(2*j-1,-2*j,-1) if x%4==1]
                    if d in A:
                        st,l=BL[d][s];b=L+st-1
                        mid=[(vs,y) for y in range(2*j,2*b+1,2)]+[(x,2*b) for x in range(vs-4,5,-4)]+([(5,2*b)] if l==1 else [(6,2*b+1),(4,2*b+1)])+[(x,2*b) for x in range(1,us-1,-4)]+[(us,y) for y in range(2*b-2,2*j-1,-2)]
                        row=[p for p in row if p[0]>vs]+mid+[p for p in row if p[0]<us]
                    else:
                        g=[t for t in X[d] if t in(s+1,s)]
                        if g:
                            h=2*(L+g[0]-1)+1;i=row.index((5,2*j));row=row[:i]+[(6,h),(4,h)]+row[i+1:]
                    poly+=[R2(p,d) for p in row]
                if any(p not in F for p in poly): print('BAR missing',M,X,A,s)
                if any(math.dist(a,b)>4+1e-9 for a,b in zip(poly,poly[1:]+poly[:1])): print('BAR step',M,X,A,s,[ (a,b) for a,b in zip(poly,poly[1:]+poly[:1]) if math.dist(a,b)>4])
                ang=sum(math.atan2(a[0]*b[1]-a[1]*b[0],a[0]*b[0]+a[1]*b[1]) for a,b in zip(poly,poly[1:]+poly[:1]))
                if abs(abs(ang)-2*math.pi)>1e-6: print('BAR wind',ang)
                S=set(poly)&remov
                if S&used: print('BAR overlap',M,X,A,s)
                used|=S
print('relay cases',c,'least clearance of breach',worst,'need',SM)
