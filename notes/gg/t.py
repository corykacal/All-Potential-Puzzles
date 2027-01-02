# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools, random, sys, time
from collections import deque
def reach(parts, fixed, N, r, w, D, start, group=True, cap=400000):
    # parts: list of cell lists; fixed: set of cells. fine positions in units of 1/N cell. N=1,r=w=0 -> whole steps
    n=len(parts)
    fixed=[tuple(f) for f in fixed]
    memo={}
    def ok1(i,a):
        k=(i,a)
        if k not in memo:
            memo[k]=all(any(abs(a[x]+N*c[x]-N*f[x])>=N-w for x in range(D)) for c in parts[i] for f in fixed)
        return memo[k]
    memo2={}
    diffs={}
    for i in range(n):
        for j in range(i): diffs[i,j]={tuple(c[x]-d[x] for x in range(D)) for c in parts[i] for d in parts[j]}
    def ok2(i,j,a,b):
        k=(i,j)+tuple(a[x]-b[x] for x in range(D))
        if k not in memo2:
            memo2[k]=all(any(abs(k[2+x]+N*e[x])>=N-r for x in range(D)) for e in diffs[i,j])
        return memo2[k]
    def ok(s): return all(ok1(i,s[i]) for i in range(n)) and all(ok2(i,j,s[i],s[j]) for i in range(n) for j in range(i))
    if not ok(start): return None
    subs=[S for k in range(1,n+1 if group else 2) for S in itertools.combinations(range(n),k)]
    seen={start}; q=deque([start])
    while q:
        s=q.popleft()
        for S in subs:
            for x in range(D):
                for e in (1,-1):
                    t=list(s)
                    for i in S:
                        l=list(t[i]); l[x]+=e; t[i]=tuple(l)
                    t=tuple(t)
                    if t not in seen and ok(t):
                        seen.add(t); q.append(t)
                        if len(seen)>cap: return 'big'
    return seen
def guided(parts, fixed, D, R=4):
    fs=set(fixed); n=len(parts)
    fit=[set(a for a in itertools.product(range(-R,R+1),repeat=D) if not any(tuple(a[x]+c[x] for x in range(D)) in fs for c in p)) for p in parts]
    for i in range(n):
        for j in range(n):
            if i==j: continue
            for a in fit[i]:
                ca={tuple(a[x]+c[x] for x in range(D)) for c in parts[i]}
                for b in fit[j]:
                    if any(tuple(b[x]+c[x] for x in range(D)) in ca for c in parts[j]):
                        for x in range(D):
                            for e in (1,-1):
                                a2=tuple(a[y]+(e if y==x else 0) for y in range(D)); b2=tuple(b[y]-(e if y==x else 0) for y in range(D))
                                if a2 in fit[i] and b2 in fit[j]: return False
    return True
def threeL():
    p=[(1,0,0),(1,0,1),(1,0,2),(0,0,2)]; q=[(0,1,0),(1,1,0),(2,1,0),(2,0,0)]; s=[(0,0,1),(0,1,1),(0,2,1),(0,2,0)]
    hollow={c for c in itertools.product(range(3),repeat=3) if min(c)==0 and c!=(0,0,0)}
    wall=[c for c in itertools.product(range(-1,4),repeat=3) if c not in hollow]
    return [p,q,s],wall
if len(sys.argv)<3:
    parts,wall=threeL()
    if len(sys.argv)>3: parts=parts
    z=((0,0,0),)*3
    print('three L guided',guided(parts,wall,3,1),flush=True)
    print('whole',len(reach(parts,wall,1,0,0,3,z)),sorted(reach(parts,wall,1,0,0,3,z)))
    for N,r,w,g in ((4,1,1,False),(5,1,1,True)):
        R=reach(parts,wall,N,r,w,3,z,group=g); one=((N,0,0),(0,N,0),(0,0,N))
        print(N,r,w,'2(r+w)<N',2*(r+w)<N, R if isinstance(R,str) else (len(R), one in R),flush=True)
    sys.exit()
sys.stdout.flush()
def connected(c,D):
    c=set(c); s=[next(iter(c))]; seen=set(s)
    while s:
        a=s.pop()
        for x in range(D):
            for e in (1,-1):
                b=tuple(a[y]+(e if y==x else 0) for y in range(D))
                if b in c and b not in seen: seen.add(b); s.append(b)
    return len(seen)==len(c)
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
t0=time.time(); tried=good=multi=bad=big=0; worse=0
while time.time()-t0<float(sys.argv[2] if len(sys.argv)>2 else 40):
    D=2 if random.random()<.6 else 3
    size=(random.randint(2,4),random.randint(2,4)) if D==2 else tuple(random.randint(1,3) for _ in range(3))
    cells=list(itertools.product(*[range(s) for s in size]))
    parts=[]; used=set(); hollow=set()
    for i in range(random.choice((2,2,3))):
        c=random.choice(cells); p={c}
        for _ in range(random.randint(0,3)):
            nb=[tuple(a[y]+(e if y==x else 0) for y in range(D)) for a in p for x in range(D) for e in (1,-1)]
            p.add(random.choice(nb))
        if p&used: continue
        used|=p; parts.append(sorted(p)); x=random.randrange(D); lo=random.randint(-2,0); hi=lo+random.randint(0,2)
        for k in range(min(lo,0),max(hi,0)+1): hollow|={tuple(v+(k if y==x else 0) for y,v in enumerate(c)) for c in p}
    if len(parts)<2: continue
    mn=[min(c[x] for c in hollow) for x in range(D)]; mx=[max(c[x] for c in hollow) for x in range(D)]
    wall=[c for c in itertools.product(*[range(mn[x]-1,mx[x]+2) for x in range(D)]) if c not in hollow]
    if len(parts)<2: continue
    tried+=1
    if not guided(parts,wall,D,3): continue
    good+=1
    st=((0,)*D,)*len(parts)
    W=reach(parts,wall,1,0,0,D,st,group=False)
    if len(W)>1: multi+=1
    for N,r,w in ((5,1,1),(7,1,2),(7,2,1)):
        F=reach(parts,wall,N,r,w,D,st,cap=12000)
        if F=='big': big+=1; continue
        G={tuple(tuple(v//N for v in a) for a in s) for s in F if all(v%N==0 for a in s for v in a)}
        if G!=W: bad+=1; print('BAD',N,r,w,parts,sorted(hollow),len(G),len(W))
    F=reach(parts,wall,4,1,1,D,st,cap=12000)
    if F!='big':
        G={tuple(tuple(v//4 for v in a) for a in s) for s in F if all(v%4==0 for a in s for v in a)}
        if G!=W:
            worse+=1
            if worse<4: print('at a quarter more',parts,sorted(hollow),len(G),len(W))
print('tried',tried,'guided',good,'with moves',multi,'bad',bad,'big',big,'more at a quarter',worse)
