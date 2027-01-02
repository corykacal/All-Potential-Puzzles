# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,r'<notes>\oks')
from core import *
import time
# all rules on four plates up to all symmetries, axes x x y z, all strokes +1 after renaming in and out
n=4
B=bits(n); ix={x:k for k,x in enumerate(B)}
def image(mask,perm,fl):
    m=0
    for k,x in enumerate(B):
        if mask>>k&1:
            y=tuple(x[perm[i]]^fl[i] for i in range(n)); m|=1<<ix[y]
    return m
perms=list(itertools.permutations(range(n))); flips=B
tab=[[ix[tuple(x[p[i]]^f[i] for i in range(n))] for x in B] for p in perms for f in flips]
# subgroup that keeps the axes x x y z and the strokes
sub=[[ix[tuple(x[p[i]]^f[i] for i in range(n))] for x in B] for p in perms for f in flips if {p[0],p[1]}=={0,1} and f[0]==f[1]]
def app(t,mask):
    m=0; k=0
    while mask:
        if mask&1: m|=1<<t[k]
        mask>>=1; k+=1
    return m
seen=bytearray(1<<16); reps=[]
for m in range(1<<16):
    if seen[m]: continue
    orb={app(t,m) for t in tab}
    for o in orb: seen[o]=1
    reps.append((m,orb))
print(len(reps),'classes',len(sub),'in the subgroup'); sys.stdout.flush()
import pickle
out={}
t0=time.time()
for m,orb in reps:
    if m==0: continue
    left=set(orb); forms=[]
    while left:
        o=min(left); forms.append(o); left-={app(t,o) for t in sub}
    R=None
    for o in forms:
        R=[x for k,x in enumerate(B) if o>>k&1]
        for axis,stroke in [((0,0,1,2),(1,1,1,1))]:
            sol=find(R,n,axis,stroke,(3,3,3))
            if sol:
                c=check(R,n,axis,stroke,sol)
                assert c=='ok',c
                out[m]=(o,axis,stroke,sol); break
        if m in out: break
    if time.time()-t0>float(sys.argv[1]): print('stopped at',m); break
bad=[m for m,_ in reps if m and m not in out]
pickle.dump((reps,out),open(r'<notes>\oks\four.pkl','wb'))
print(len(out),'classes found,',len(bad),'left, time',round(time.time()-t0))
for m in bad: print(m,sum(1 for k in range(16) if m>>k&1),' '.join(''.join(map(str,x)) for k,x in enumerate(B) if m>>k&1))
