# random walk among one-sided surfaces with boundary, looking for few mirrors
import sys, random, time
from mob import analyse
from mirrors import sections, cover, close
seeds={'443':([4,4,3],{(0,1):{(1,2),(0,0)},(0,2):{(2,0),(3,0)},(1,2):{(1,2),(2,2)}}),
 '444':([4,4,4],{(0,1):{(1,1)},(0,2):{(3,2),(3,3),(0,0)},(1,2):{(3,3),(2,1),(0,0)}}),
 '3333':([3]*4,{(0,1):{(0,2)},(0,2):{(2,2)},(0,3):{(1,2)},(1,2):{(1,1)},(1,3):{(0,0)},(2,3):{(2,2),(0,0)}}),
 '554':([5,5,4],None),
 '3333b':([3]*4,{(0,1):{(0,2)},(0,2):{(2,2)},(0,3):{(0,2)},(1,2):{(1,1)},(1,3):{(0,0),(1,2),(2,2)},(2,3):{(0,0),(0,2),(2,2)}}),
 '4433':([4,4,3,3],{(0,1):{(0,2)}|{(3,b) for b in range(4)}|{(a,3) for a in range(4)},(0,2):{(2,2)},(0,3):{(0,2)},(1,2):{(1,1)},(1,3):{(0,0),(1,2),(2,2)},(2,3):{(0,0),(0,2),(2,2)}})}
name,tmax,sd=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]); rnd=random.Random(sd)
sizes,cur=seeds[name]
if cur is None:                                # widen the small one
    cur={k:set(v) for k,v in seeds['443'][1].items()}
    cur[0,1]|={(4,b) for b in range(5)}|{(a,4) for a in range(5)}; cur[0,2]|={(a,3) for a in range(5)}
N=len(sizes); pairs=[(i,j) for i in range(N) for j in range(i+1,N)]
cur={p:set(cur.get(p,())) for p in pairs}
def good(s):
    res,P=analyse(sizes,s)
    return len(res)==1 and res[0][1]=='surface' and res[0][4]=='NOT orientable' and res[0][6]>0, res, P
t0=time.time(); seen=set(); best=99; n=0
while time.time()-t0<tmax:
    s={p:set(v) for p,v in cur.items()}
    for _ in range(rnd.choice((1,1,1,2,2,3))):
        p=rnd.choice(pairs); q=(rnd.randrange(sizes[p[0]]),rnd.randrange(sizes[p[1]])); s[p]^={q}
    ok,res,P=good(s)
    if not ok: continue
    cur=s; key=frozenset(P)
    if key in seen: continue
    seen.add(key); n+=1
    _,rim,found=sections(sizes,s); b=cover(rim,found,min(best-1,5))
    if b and len(b)<best:
        best=len(b); t,bad,Q,rep=close(sizes,s,b)
        print(name,'bars',N+best,'poses',len(Q),'chi,orientable',rep,'band',res,'studs',{k:sorted(v) for k,v in s.items() if v},'boxes',b,round(time.time()-t0,1),'s',flush=True)
print(name,sd,'bands seen',n,'best',best)
