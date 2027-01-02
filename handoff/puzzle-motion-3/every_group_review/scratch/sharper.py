# Which length lists pass the link test? Compare with the arithmetic condition: {1} union T is Sidon and 3 is not in T
import itertools, sys
sys.path.insert(0,'.')
from own_links import *
def sidon1(T):
    P=sorted(set(T)|{1})
    if len(P)!=len(T)+1: return False
    s=[a+b for i,a in enumerate(P) for b in P[i:]]
    return len(set(s))==len(s) and 3 not in T
import io, contextlib
def ok(G,T,m):
    with contextlib.redirect_stdout(io.StringIO()):
        xs,turn,ans=report('',G,T,m)
    f=lambda v: 99 if v is None else v
    return min(map(f,xs))>=4 and min(map(f,turn))>=5 and min(map(f,ans))>=4
bad=0; cnt=0; good=0
for name,G,top in (('C2',cyc(2),14),('C3',cyc(3),12),('C4',cyc(4),12),('S3part',None,0)):
    if G is None: continue
    n=len(G)
    for T in itertools.combinations(range(1,top),n-1):
        T=[0]+list(T); m=3*max(T)+4
        a=sidon1(T); b=ok(G,T,m); cnt+=1; good+=a
        if a!=b: bad+=1; print('mismatch',name,T,a,b)
print('lists',cnt,'good',good,'mismatches',bad)
for name,G,T in (('C2',cyc(2),[0,4]),('C3',cyc(3),[0,4,6]),('C4',cyc(4),[0,4,9,11]),('C5',cyc(5),[0,4,10,12,17]),('S3',sym(3),[0,4,10,18,23,25]),('Q8',q8(),[0,5,12,25,27,35,41,44])):
    print(name,T,sidon1(T),ok(G,T,3*max(T)+4))
