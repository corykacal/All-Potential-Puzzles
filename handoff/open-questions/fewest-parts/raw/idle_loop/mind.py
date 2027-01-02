# minimal hole sets D containing 0 with no 3-face meeting D in exactly one point
import sys
from itertools import combinations,permutations
n=int(sys.argv[1]); N=1<<n
faces=[]
for T in combinations(range(n),3):
    t=sum(1<<k for k in T)
    for v in range(N):
        if v&t==0:
            f=0
            for m in range(8):
                f|=1<<(v|sum(1<<T[k] for k in range(3) if m>>k&1))
            faces.append(f)
perms=[[sum(1<<p[k] for k in range(n) if v>>k&1) for v in range(N)] for p in permutations(range(n))]
def canon(D):
    L=[v for v in range(N) if D>>v&1]
    return min(sum(1<<p[v] for v in L) for p in perms)
def viol(D):
    best=None
    for f in faces:
        x=f&D
        if x and x&(x-1)==0: return f&~D
    return 0
seen=set(); out=set(); st=[1]
# depth first by size; keep all closed sets found, then filter minimal
level={1}
while level:
    nxt=set()
    for D in level:
        if any((m&D)==m for m in out): continue   # contains a closed set (not up to symmetry; final filter below)
        r=viol(D)
        if not r: out.add(D); continue
        while r:
            b=r&-r; r^=b; nxt.add(canon(D|b))
    # remove supersets of symmetric images of out
    level=nxt
    print(len(level),len(out),file=sys.stderr)
# minimality filter
res=[]
for D in out:
    ok=True
    L=[v for v in range(1,N) if D>>v&1]
    # minimal iff greatest closed subset... test: no image of smaller out inside
    for E in out:
        if bin(E).count('1')<bin(D).count('1'):
            Le=[v for v in range(N) if E>>v&1]
            if any(all(D>>p[v]&1 for v in Le) for p in perms): ok=False;break
    if ok: res.append(D)
print(len(res))
for D in sorted(res,key=lambda d:bin(d).count('1')): print(bin(D).count('1'),[format(v,'0%db'%n) for v in range(N) if D>>v&1])
open(f'mind{n}.txt','w').write('\n'.join(map(str,res)))
