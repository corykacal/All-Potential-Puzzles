# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys,random,time; sys.path[:0]=['lab',sys.argv[1]]
from mini import *
random.seed(5)
K=(3,3,4)  # places; bar 2 is the key, place 3 is out
PR=[(0,1),(0,2),(1,2)]
def enc(P): # thermometer bits
    s=0;i=0
    for p,k in zip(P,K):
        for j in range(k-1): s|=(p>j)<<(i+j)
        i+=k-1
    return s
best={}
t0=time.time()
allP=list(product(*map(range,K)))
def rs(k,key): 
    return frozenset(x for x in range(k) if random.random()<.5 and not(key and x==3))
while time.time()-t0<60:
    bad=[]
    for a,b in PR:
        bad.append([(rs(K[a],a==2),rs(K[b],b==2)) for _ in range(2)])
    ok={P for P in allP if not any(P[a] in S and P[b] in T for (a,b),l in zip(PR,bad) for S,T in l)}
    if (0,0,0) not in ok or not any(P[2]==3 for P in ok): continue
    far={(0,0,0):0};l=deque(far);d=None
    while l:
        P=l.popleft()
        if P[2]==3 and d is None: d=far[P]
        for i in range(3):
            for e in(-1,1):
                Q=P[:i]+(P[i]+e,)+P[i+1:]
                if Q in ok and Q not in far: far[Q]=far[P]+1; l.append(Q)
    if d is None or d<8: continue
    br=sum(1 for P in far if sum(P[:i]+(P[i]+e,)+P[i+1:] in far for i in range(3) for e in(-1,1))>2)
    key=(d,br)
    if key in best and best[key][0]<=sum(len(S)*len(T)>0 for l_ in bad for S,T in l_) : continue
    r=cover({enc(P) for P in ok},7)
    if r is None: continue
    m=len(r[0])
    if key not in best or m<best[key][0]: best[key]=(m,len(ok),len(far),[[tuple(map(sorted,x)) for x in l_] for l_ in bad])
for k in sorted(best): print(k,best[k])
