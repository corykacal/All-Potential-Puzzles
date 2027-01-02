"""Collect K4 cubes, then glue a fourth loop and look for K3,3 and the prism."""
import pickle,time,sys
from collections import Counter
from glue import *
def canon(T): return min(tuple(sorted((f,tuple(sorted(S))) for f,S in U.items())) for U in copies(T))
t0=time.time();lim=float(sys.argv[1])
th=pickle.load(open('thetas.pkl','rb'))
items=sorted(th.items(),key=lambda kv:(kv[1][0][0]*kv[1][0][1]*kv[1][0][2]))
seen=set();reps=[]
for key,info in items:
    T=dict(key);c=canon(T)
    if c in seen: continue
    seen.add(c);reps.append(T)
    if len(reps)>=60: break
LC={l:copies(scale(LOOP,l)) for l in (1,2,3,4)}
K4={}
for l in (1,2,3):
    for T0 in reps:
        for T2 in LC[l]:
            def found(T,K,b1,br,ends):
                if isk4(b1,br,ends):
                    N=norm(T);K4.setdefault(canon(N),N)
            glue(T0,T2,3,found,t0+lim*.45)
    print('K4 classes',l,len(K4),round(time.time()-t0,1),flush=True)
L=sorted(K4.values(),key=lambda T:size(T)[0]*size(T)[1]*size(T)[2])
pickle.dump(L,open('k4s.pkl','wb'))
print([sorted(size(T)) for T in L[:10]],flush=True)
cnt=Counter();best={}
for k,l in ((1,1),(1,2),(1,3),(2,1),(1,4),(2,2),(2,3)):
    for T0 in L[:40]:
        T1=scale(T0,k)
        for T2 in LC[l]:
            def found(T,K,b1,br,ends):
                e=Counter((min(a,b),max(a,b)) for a,b in ends)
                simple=len(br)==6 and len(e)==9 and all(a!=b for a,b in ends)
                if not simple: cnt['other']+=1;return
                adj={v:{b for a,b in ends if a==v} for v in br}
                tri=any(y in adj[x] and z in adj[x] and z in adj[y] for x,y,z in combinations(br,3))
                name='prism' if tri else 'K33';cnt[name]+=1
                v=sorted(size(norm(T)))
                if name not in best or v[0]*v[1]*v[2]<best[name][0]: best[name]=(v[0]*v[1]*v[2],v,norm(T))
            glue(T1,T2,4,found,t0+lim)
    print(k,l,round(time.time()-t0,1),dict(cnt),{n:b[1] for n,b in best.items()},flush=True)
    pickle.dump(best,open('best33.pkl','wb'))
    if time.time()>t0+lim: break
