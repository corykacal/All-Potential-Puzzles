import itertools
from collections import deque
def track(code,H=6,w=None):
    st=[0]+list(code)+[H]; h=[0]; lev=[0]
    hh=[0]
    for x in (w or [1]*H): hh.append(hh[-1]+x)
    out=[0]
    for a,b in zip(st,st[1:]):
        t=hh[b]; s=1 if t>out[-1] else -1
        while out[-1]!=t: out.append(out[-1]+s)
    return out
def minima(vis,hid,H):
    """least word with hid[0] surviving; least word with hid[0] ok but hid[1] dead (or visible only when hid[0] is None)"""
    nb=[{} for _ in vis+hid]
    tr=vis+hid
    def step(k,S,h): 
        t=tr[k]; return frozenset(j for i in S for j in(i-1,i+1) if 0<=j<len(t) and t[j]==h)
    s=tuple(frozenset([0]) for _ in tr); q=deque([(0,s,0)]); seen={(0,s)}; D={}
    while q:
        h,S,d=q.popleft()
        if h==H:
            key=tuple(bool(x) for x in S[len(vis):]); D.setdefault(key,d); continue
        for h2 in(h-1,h+1):
            if h2<0: continue
            T=tuple(step(k,x,h2) for k,x in enumerate(S))
            if all(T[:len(vis)]) and (h2,T) not in seen: seen.add((h2,T)); q.append((h2,T,d+1))
    return D
A=(3,2,5,1);B=(4,1,3,2)
vis=[track(A),track(B)]
C=[]
for m in range(7):
    D=minima(vis,[track((3,2)*m),track((3,2)*(m+1))],6); C.append(D[(True,False)])
print('C',C,'D0',minima(vis,[],6))
from functools import lru_cache
@lru_cache(None)
def V(l,r): return 0 if l==r else min(C[j]+max(V(l,j),V(j+1,r)) for j in range(l,r))
print('minimax',V(0,7),[C[j]+max(V(0,j),V(j+1,7)) for j in range(7)],'fixed',sum(C))
# census
codes=[c for n in(2,4) for c in itertools.product(range(1,6),repeat=n) if all((c[i]>c[i+1]) if i%2==0 else (c[i]<c[i+1]) for i in range(n-1))]
cnt={};T={c:track(c) for c in codes}; h32=track((3,2)); one=[]
for a,b in itertools.combinations(codes,2):
    D=minima([T[a],T[b]],[h32],6); d0=min(D.values()); ok=D.get((True,)); no=D.get((False,))
    k='raise' if ok!=d0 else 'tie' if no==d0 else 'all survive' if no is None else 'longer only'
    if k=='longer only': one.append((a,b,d0,no))
    cnt[k]=cnt.get(k,0)+1
print(len(codes),cnt,one)
# band widths
import random; random.seed(5)
for _ in range(120):
    w=[random.randint(1,5) for _ in range(6)]; n=random.randint(0,4); m=random.randint(0,4)
    v=[track(A,6,w),track((4,)+(2,3)*n+(1,3,2),6,w)]
    D=minima(v,[track((3,2)*m,6,w),track((3,2)*(m+1),6,w)],sum(w))
    P=lambda r:w[1]+(2*r+1)*w[2]+w[3]
    E=w[0]+3*w[4]+w[5]; Dm=E+4*P(max(1,m))+P(max(1,n,m)); Cm=Dm if m else Dm+(2*(w[1]+w[2]+1) if n==0 else 2*(P(n)+w[3]+w[2]+1))
    got=min(x for k,x in D.items() if k[0]),D.get((True,False))
    assert got==(Dm,Cm),(w,n,m,got,Dm,Cm)
print('bands ok')
