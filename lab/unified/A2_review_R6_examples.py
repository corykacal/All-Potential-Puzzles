"""Referee R6: checks on explicit complexes, companion to REVIEW_R6.md.   Usage: python3 -B A2_review_R6_examples.py   (about 35 s, one process)
Optional: python3 -B A2_review_R6_examples.py --cross PATH_TO_BINARY   compares this solver, review_R6_metric.cpp and the author's A2_check.py.
Integers and Fractions throughout, except the linear programs (HiGHS, compared with a closed formula) and the torus sampling (floats)."""
import heapq, itertools, math, os, random, subprocess, sys
from collections import deque, defaultdict
from fractions import Fraction as Q
import networkx as nx

def cyc(n,i,j): return min((i-j)%n,(j-i)%n)

# ---- exact infimal travel of ONE piecewise linear reading, written independently of review_R6_metric.cpp ------------------------------
def solver(S,f,up=1,down=1):
    """S: maximal simplices (tuples of sortable names); f: name -> int. Nodes: simplex-at-level, edge-at-level, vertex. Moves inside a
    level of one simplex are free; one level up costs `up`, one level down costs `down`. Returns src -> {vertex: least price}."""
    byv=defaultdict(list); bye=defaultdict(list)
    for s,t in enumerate(S):
        for a in t: byv[a].append(s)
        for e in itertools.combinations(sorted(t),2): bye[e].append(s)
    lo=[min(f[a] for a in t) for t in S]; hi=[max(f[a] for a in t) for t in S]
    def nbrs(x):
        if x[0]=='v': return [(('s',s,f[x[1]]),0) for s in byv[x[1]]]
        if x[0]=='e': return [(('s',s,x[2]),0) for s in bye[x[1]]]
        _,s,t=x; out=[(('v',a),0) for a in S[s] if f[a]==t]
        out+=[(('e',e,t),0) for e in itertools.combinations(sorted(S[s]),2) if min(f[e[0]],f[e[1]])<t<max(f[e[0]],f[e[1]])]
        if t<hi[s]: out.append((('s',s,t+1),up))
        if t>lo[s]: out.append((('s',s,t-1),down))
        return out
    def run(src):
        D={('v',src):0}; h=[(0,0,('v',src))]; c=0
        while h:
            d,_,x=heapq.heappop(h)
            if d>D[x]: continue
            for y,w in nbrs(x):
                if y not in D or d+w<D[y]: D[y]=d+w; c+=1; heapq.heappush(h,(d+w,c,y))
        return {x[1]:d for x,d in D.items() if x[0]=='v'}
    return run
def grid(n,m):
    return [t for x in range(n) for y in range(m) for t in (((x,y),(x+1,y),(x+1,y+1)),((x,y),(x,y+1),(x+1,y+1)))]

# ---- 1. one reading, exact seat distances, a filled undistorted square ---------------------------------------------------------------
def parallel_edge():
    U=6; zig=lambda x: min(x%(2*U),2*U-x%(2*U))                     # slope one, 0,1,0,1 units at x=0,1,2,3 units
    S=grid(3*U,3); f={v:zig(v[0]) for t in S for v in t}; s=[(k*U,0) for k in range(4)]   # s1,s2,s3,s0; fourth side: right, top, left
    alone=solver(S,f); A=[[Q(alone(a)[b],U) for b in s] for a in s]
    c=[(3*U,0)]+[(100,i) for i in range(1,U)]+[(0,0)]               # the extra, unfilled edge from s0 (reading 1) to s1 (reading 0)
    for i in range(1,U): f[c[i]]=U-i
    full=solver(S+[(c[i],c[i+1]) for i in range(U)],f); D=[[Q(full(a)[b],U) for b in s] for a in s]
    assert D==[[cyc(4,i,j) for j in range(4)] for i in range(4)] and A==[[abs(i-j) for j in range(4)] for i in range(4)]
    print("1. filled square plus ONE parallel edge: one reading gives D = word distance on the four states exactly (fourth side alone costs",A[0][3],")")

# ---- 2. the sharp constant min(floor(n/2), n/3+1) ------------------------------------------------------------------------------------
def tree(n,off=Q(0)):
    """heights of the n vertices above the root and branch heights between neighbours"""
    L=Q(n,3); P=[k+off for k in range(n)]; arc=[int(p//L) for p in P]; m=[min(p-a*L,L-(p-a*L)) for p,a in zip(P,arc)]
    return [Q(n,6)+y for y in m],[min(m[k],m[(k+1)%n]) if arc[k]==arc[(k+1)%n] else Q(0) for k in range(n)]
def sharp():
    for n in range(3,81):
        for off in (Q(0),Q(1,2),Q(1,7)):
            h,b=tree(n,off)
            def d(i,j):
                i,j=min(i,j),max(i,j); return h[i]+h[j]-2*max(min(b[i:j]),min(b[j:]+b[:i]))
            assert all(0<=b[k]<=min(h[k],h[(k+1)%n]) for k in range(n)) and max(d(k,(k+1)%n) for k in range(n))<=Q(n+3,3)
            assert all(d(i,j)>=cyc(n,i,j) for i in range(n) for j in range(i))
    print("2. explicit tree: side cost <= n/3+1, distances >= cyclic distance, 3<=n<=80, three offsets")
    out=[]
    for n in range(3,13):                                           # the same tree as an actual reading min(contour, radius) on a disc
        h,b=([Q(n//2,2)]*n,[Q(0)]*n) if n//2<=Q(n+3,3) else tree(n)
        h=[6*x for x in h]; b=[6*x for x in b]; assert all(x.denominator==1 for x in h+b); h=list(map(int,h)); b=list(map(int,b))
        ring=[]; at=[]
        for k in range(n): at.append(len(ring)); ring+=list(range(h[k],b[k],-1))+list(range(b[k],h[(k+1)%n]))
        N=len(ring); R=max(h); f={(0,0):0,**{(r,x):min(ring[x],r) for r in range(1,R+1) for x in range(N)}}
        S=[((0,0),(1,x),(1,(x+1)%N)) for x in range(N)]
        for r in range(1,R):
            for x in range(N): y=(x+1)%N; S+=[((r,x),(r+1,x),(r+1,y)),((r,x),(r,y),(r+1,y))]
        run=solver(S,f); c1=min(Q(run((R,at[i]))[R,at[j]],6*cyc(n,i,j)) for i in range(n) for j in range(i))
        c2=Q(max((at+[N])[k+1]-at[k] for k in range(n)),6); best=min(Q(n//2),Q(n+3,3)); assert c2/c1==best
        out.append(f"{n}:{best}({max(Q(n//4),Q(2*(n//2),n-2)) if n>3 else 1})")
    print("   attained c2/c1 on triangulated discs, with the note's lower bound in brackets:  "+"  ".join(out))
    import numpy as np
    from scipy.optimize import linprog
    from functools import lru_cache
    @lru_cache(None)
    def tri(i,j):
        if j-i<2: return (frozenset(),)
        return tuple(frozenset(set(A)|set(B)|({(i,k)} if k-i>1 else set())|({(k,j)} if j-k>1 else set())) for k in range(i+1,j) for A in tri(i,k) for B in tri(k,j))
    for n in range(3,12):
        seen=set(); best=9e9
        for T in tri(0,n-1):
            key=min(tuple(sorted(tuple(sorted(((g*a+r)%n,(g*b+r)%n))) for a,b in T)) for r in range(n) for g in (1,-1))
            if key in seen: continue
            seen.add(key); Sp=[{i} for i in range(n)]+[set(range(a,b)) for a,b in T]; A=[];B=[]
            for i,j in itertools.combinations(range(n),2):
                row=[float((i in s)!=(j in s)) for s in Sp]; A.append([-x for x in row]+[0.]); B.append(-cyc(n,i,j))
                if cyc(n,i,j)==1: A.append(row+[-1.]); B.append(0.)
            best=min(best,linprog([0.]*len(Sp)+[1.],A_ub=np.array(A),b_ub=np.array(B),bounds=[(0,None)]*(len(Sp)+1),method='highs').fun)
        assert abs(best-float(min(Q(n//2),Q(n+3,3))))<1e-7
    print("   linear programs over all planar trees: the optimum equals min(floor(n/2), n/3+1) for 3<=n<=11")

# ---- 3. block graphs ------------------------------------------------------------------------------------------------------------------
def blocks():
    tot=blk=poly=0; first=None
    for G in nx.graph_atlas_g():
        if G.number_of_nodes()<2 or not nx.is_connected(G): continue
        tot+=1; d=dict(nx.all_pairs_shortest_path_length(G)); four=True; dom=False; a1=False
        isb=all(2*G.subgraph(B).number_of_edges()==len(B)*(len(B)-1) for B in nx.biconnected_components(G))
        for a,b,c,e in itertools.combinations(G,4):
            P=[sorted((d[a][b],d[c][e])),sorted((d[a][c],d[b][e])),sorted((d[a][e],d[b][c]))]; s=sorted(map(sum,P)); four&=s[1]==s[2]
            for i in range(3):
                o=sorted(P[j] for j in range(3) if j!=i); k=P[i][0]
                dom|=all(x[0]<=P[i][0] and x[1]<=P[i][1] and x!=P[i] for x in o)        # larger sum for EVERY strictly increasing F
                a1|=k>=2 and P[i]==[k,k] and o in (sorted([[1,1],[k-1,k-1]]),sorted([[1,1],[k-1,k]]))
        assert four==isb and dom==(not isb) and not(a1 and isb); blk+=isb; poly+=a1
        if not isb and not a1 and first is None: first=sorted(G.edges)
    print(f"3. all {tot} connected graphs on 2..7 vertices: four-point condition <=> block graph ({blk}). Of the {tot-blk} others {poly} contain the polygon")
    print(f"   quadruple of A1 Theorem 3; the smallest without it is the diamond {first}. All {tot-blk} violate the inequality for every increasing F")

# ---- 4. class by class exactness for the filled relation a^3, in the universal cover --------------------------------------------------
def a_cubed():
    U=4; ring=[abs(U-x) for x in range(2*U)]*3; N=len(ring); S=[]; f={}
    for c in range(3):                                              # three discs with a common boundary circle
        P=lambda r,x: (9,9,x%N) if r==U+1 else (c,r,x%N if r else 0)
        for r in range(U+2):
            for x in range(N): f[P(r,x)]=min(ring[x],r)
        S+=[(P(0,0),P(1,x),P(1,x+1)) for x in range(N)]+[t for r in range(1,U+1) for x in range(N) for t in ((P(r,x),P(r+1,x),P(r+1,x+1)),(P(r,x),P(r,x+1),P(r+1,x+1)))]
    r=solver(S,f); assert all(r((9,9,2*U*i))[9,9,2*U*j]==2*U*(i!=j) for i in range(3) for j in range(3))
    print("4. relation a^3 filled: one reading gives class-by-class travel 0,1,1 = word length in Z/3 (block graph case)")

# ---- 5. directional prices -----------------------------------------------------------------------------------------------------------
def directed():
    rnd=random.Random(3); n=0
    for _ in range(25):
        S=grid(5,5); V=sorted({v for t in S for v in t}); f={v:rnd.randint(0,12) for v in V}; a,b=rnd.randint(0,5),rnd.randint(0,5)
        r=solver(S,f,a,b); s=solver(S,f); P=rnd.sample(V,5); D={p:r(p) for p in P}; E={p:s(p) for p in P}
        for p in P:
            for q in P: assert D[p][q]-D[q][p]==(a-b)*(f[q]-f[p]) and D[p][q]+D[q][p]==(a+b)*E[p][q]; n+=1
    for m in range(3,60): assert all(min(k,(m-k)*(m-1))==k for k in range(1,m))      # unfilled directed m-cycle, one-sided angle counter
    print("5. directional price on discs: D(p,q)-D(q,p)=(a-b)(g(q)-g(p)) and D(p,q)+D(q,p)=(a+b)*(undirected D) on",n,"pairs; angle counter exact on open cycles")

# ---- 6. two readings, explicit simplicial collar (REVIEW_R6, repair R2) ----------------------------------------------------------------
def faces(S): return {frozenset(t) for s in S for k in range(1,len(s)+1) for t in itertools.combinations(s,k)}
def flags(S): return {tuple(frozenset(p[:k]) for k in range(1,len(p)+1)) for s in S for p in itertools.permutations(s)}
def two(K,edges,N,sources=12,q=2):
    """Dijkstra along straight segments between points of step 1/q on edges of sd sd K. This only gives upper bounds for D, so it can
    reveal a shortcut but cannot prove there is none. Returns (#pairs, #shortcuts, largest gain, diam K^1)."""
    L1=faces(edges); J=flags(K); CJ=faces(J); T=flags(J); inL=lambda s: all(v in L1 for v in s)
    def h(s):
        t=[v for v in s if v in L1]; return (Q(sum(len(v)==2 for v in t),2*len(t)) if t else Q(0), Q(0) if inL(s) else N)
    H={s:h(s) for s in CJ}; num={s:i for i,s in enumerate(CJ)}; val={}; adj=defaultdict(set)
    for t in T:
        P=set()
        for a,b in itertools.combinations(sorted(t,key=num.get),2):
            for k in range(q+1):
                x=(num[a],0,0) if k==0 else (num[b],0,0) if k==q else (num[a],num[b],k); val[x]=tuple(((q-k)*y+k*z)/q for y,z in zip(H[a],H[b])); P.add(x)
        for x in P: adj[x]|=P
    Lv=[v for v in CJ if inL(v)]; g={v:[w for w in Lv if v<w or w<v] for v in Lv}
    def graph(s):
        D={s:0}; d=deque([s])
        while d:
            x=d.popleft()
            for y in g[x]:
                if y not in D: D[y]=D[x]+1; d.append(y)
        return {k:Q(x,4) for k,x in D.items()}
    short=0; worst=Q(0); den=math.lcm(*(y.denominator for x in val.values() for y in x)); W={k:(int(a*den),int(b*den)) for k,(a,b) in val.items()}
    for s in Lv[:sources]:
        d=graph(s); D={(num[s],0,0):0}; hp=[(0,(num[s],0,0))]
        while hp:
            e,x=heapq.heappop(hp)
            if e>D[x]: continue
            for y in adj[x]:
                w=e+abs(W[y][0]-W[x][0])+abs(W[y][1]-W[x][1])
                if w<D.get(y,1<<60): D[y]=w; heapq.heappush(hp,(w,y))
        for t in Lv:
            z=Q(D[num[t],0,0],den); assert z<=d[t]
            if z<d[t]: short+=1; worst=max(worst,d[t]-z)
    return sources*len(Lv),short,str(worst),str(max(max(graph(s).values()) for s in Lv))
def two_readings():
    tet=[(0,1,2,3)]; E=list(itertools.combinations(range(4),2)); mix=[(0,1,2),(0,1,3),(0,2,3),(1,2,3,4),(4,5)]; E3={tuple(sorted(e)) for s in mix for e in itertools.combinations(s,2)}
    ng=lambda n:([(99,i,(i+1)%n) for i in range(n)],[(i,(i+1)%n) for i in range(n)])
    print("6. two readings (pairs, shortcuts, largest gain, diam K^1):")
    for name,K,e,good,bad in (("solid tetrahedron",tet,E,Q(1),Q(1,8)),("mixed 1-2-3-dimensional complex",mix,E3,Q(3,2),Q(1,8)),("filled 12-gon",*ng(12),Q(3),Q(1,4))):
        r=two(K,e,good); assert r[1]==0; w=two(K,e,bad); assert w[1]>0; print(f"   {name}: N={good} -> {r};  too shallow N={bad} -> {w}")

# ---- 7. two readings on a 3-torus: fibres with an essential loop ------------------------------------------------------------------------
def torus(n=3,maps=8,samples=150):
    rnd=random.Random(5); V=list(itertools.product(range(n),repeat=3)); T=[]; res=[]
    for c in V:
        for p in itertools.permutations(range(3)):
            x=list(c); t=[tuple(x)]
            for i in p: x[i]+=1; t.append(tuple(x))
            T.append(t)
    for _ in range(maps):
        H={v:(rnd.random(),rnd.random()) for v in V}; val=lambda v: H[tuple(x%n for x in v)]; found=0
        for _ in range(samples):
            t=rnd.choice(T); lam=[rnd.expovariate(1) for _ in t]; y=[sum(l*val(v)[k] for l,v in zip(lam,t))/sum(lam) for k in (0,1)]; g=defaultdict(list)
            for ti,t in enumerate(T):
                pts=[]
                for om in range(4):
                    F=[t[i] for i in range(4) if i!=om]; (a1,a2),(b1,b2),(c1,c2)=map(val,F); det=(b1-a1)*(c2-a2)-(c1-a1)*(b2-a2)
                    u=((y[0]-a1)*(c2-a2)-(c1-a1)*(y[1]-a2))/det; w=((b1-a1)*(y[1]-a2)-(y[0]-a1)*(b2-a2))/det
                    if u>0 and w>0 and u+w<1: pts.append((tuple(sorted(tuple(x%n for x in v) for v in F)),[F[0][i]+u*(F[1][i]-F[0][i])+w*(F[2][i]-F[0][i]) for i in range(3)]))
                if len(pts)==2:
                    (k1,p1),(k2,p2)=pts; g[k1].append((k2,[b-a for a,b in zip(p1,p2)],ti)); g[k2].append((k1,[a-b for a,b in zip(p1,p2)],ti))
            seen=set(); hit=False
            for s in g:
                cur=s; tot=[0,0,0]; last=None
                while s not in seen or cur!=s:
                    seen.add(cur); nx_=[e for e in g[cur] if e[2]!=last]
                    if not nx_: break
                    tot=[a+b for a,b in zip(tot,nx_[0][1])]; last=nx_[0][2]; cur=nx_[0][0]
                    if cur==s: hit|=max(map(abs,tot))>.5; break
            found+=hit
        res.append(found)
    assert min(res)>0; print(f"7. random planar readings on a 3-torus: fibres through {samples} random points containing a loop essential in H_1, per map: {res}")

# ---- 8. directed prices: a filled a^n = 1 next to ONE parallel unfilled command ---------------------------------------------------------
def directed_filled():
    """circle-valued reading, price 1 up and n-1 down. v_i at level i; the last a-side descends from n-1 to 0; the extra command b rises by one"""
    for n in range(3,10):
        ring=[(0,i) for i in range(n)]+[(1,k) for k in range(n-2,0,-1)]; f={**{x:x[1] for x in ring},(2,0):0}
        run=solver([(ring[i],ring[(i+1)%len(ring)],(2,0)) for i in range(len(ring))],f,1,n-1); W=[[run((0,i))[(0,j)] for j in range(n)] for i in range(n)]
        assert W[n-1][0]==(n-1)**2 and W!=[[(j-i)%n for j in range(n)] for i in range(n)]      # the filled cycle alone: its last step is dear
        W[n-1][0]=min(W[n-1][0],1); W[0][n-1]=min(W[0][n-1],n-1)                               # b from v_{n-1} to v_0, forward and backward
        for k in range(n):
            for i in range(n):
                for j in range(n): W[i][j]=min(W[i][j],W[i][k]+W[k][j])
        assert W==[[(j-i)%n for j in range(n)] for i in range(n)]
    print("8. a^n=1 filled plus ONE parallel open command, 3<=n<=9: one circle-valued reading gives the directed distance exactly")

# ---- optional: three separately written exact solvers ------------------------------------------------------------------------------------
def cross(binary):
    src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'A2_check.py')).read(); ns={}
    exec(compile(src[:src.index("one_reading(); collar(); cycles()")],'A2_check.py','exec'),ns); rnd=random.Random(11); num=0
    for trial in range(160):
        N,T=ns['grid'](rnd.choice((3,4,5,6)),rnd.random()<.5); used=sorted({a for t in T for a in t}); P=rnd.sample(used,8)
        g=rnd.sample(range(N),N) if trial%2 else [rnd.randint(0,rnd.choice((3,9))) for _ in range(N)]
        A=ns['reading_distance'](N,T,g,P); run=solver(T,{v:g[v] for v in used}); B=[run(p) for p in P]
        text=f"{N} {len(T)}\n"+"\n".join(" ".join(map(str,t)) for t in T)+"\n"+" ".join(map(str,g))+f"\n{len(P)} "+" ".join(map(str,P))
        C=[list(map(int,l.split())) for l in subprocess.run([binary,'-'],input=text,capture_output=True,text=True,check=True).stdout.strip().split("\n")]
        for i,p in enumerate(P):
            for j,q in enumerate(P): assert A[p,q]==B[i][q]==C[i][j]; num+=1
    print("three solvers agree on",num,"distances in 160 random discs and annuli, half of them with ties")

if len(sys.argv)==3 and sys.argv[1]=='--cross': cross(sys.argv[2])
else: parallel_edge(); sharp(); blocks(); a_cubed(); directed(); two_readings(); torus(); directed_filled()
