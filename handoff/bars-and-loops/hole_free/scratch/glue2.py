import pickle,sys,time
from collections import Counter
from glue import *
th=pickle.load(open('thetas.pkl','rb'))
def canon(T):
    return min(tuple(sorted((f,tuple(sorted(S))) for f,S in U.items())) for U in copies(T))
t0=time.time();lim=float(sys.argv[1]);part=int(sys.argv[2])
items=sorted(th.items(),key=lambda kv:(kv[1][0][0]*kv[1][0][1]*kv[1][0][2]))
seen=set();reps=[]
for key,info in items:
    T=dict(key)
    c=canon(T)
    if c in seen: continue
    seen.add(c);reps.append((info,T))
    if len(reps)>=60 or time.time()>t0+12: break
print(len(reps),'theta classes',[r[0][0] for r in reps[:12]],round(time.time()-t0,1),flush=True)
cnt=Counter();best={}
LC={l:copies(scale(LOOP,l)) for l in (1,2,3,4)}
for k,l in ((1,1),(1,2),(2,1),(2,2),(2,3),(3,2)):
    for info,T0 in reps[part::1]:
        T1=scale(T0,k)
        for T2 in LC[l]:
            def found(T,K,b1,br,ends):
                deg=tuple(sorted(Counter(a for a,b in ends).values()))
                mult=tuple(sorted(Counter((min(a,b),max(a,b)) for a,b in ends).values()))
                t=(b1,deg,mult);cnt[t]+=1
                v=sorted(size(norm(T)))
                if t not in best or v[0]*v[1]*v[2]<best[t][0]: best[t]=(v[0]*v[1]*v[2],v,norm(T))
            glue(T1,T2,3,found,t0+lim)
        if time.time()>t0+lim: break
    print(k,l,round(time.time()-t0,1),{t:(c,best[t][1]) for t,c in cnt.most_common(6)},flush=True)
    if any(t[0]==3 and len(t[1])==4 and t[2]==(2,)*6 for t in cnt): print('K4!')
    if time.time()>t0+lim: break
pickle.dump(best,open('best%d.pkl'%part,'wb'))
