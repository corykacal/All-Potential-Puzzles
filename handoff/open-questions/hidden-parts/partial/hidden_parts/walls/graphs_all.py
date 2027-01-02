import itertools,subprocess,sys,random
from collections import Counter,defaultdict
N=int(sys.argv[1]);maxE=int(sys.argv[2]);sample=int(sys.argv[3])
P=list(itertools.combinations(range(N),2))
def conn(vs,es):
    vs=set(vs); 
    if not vs:return True
    x=next(iter(vs));st=[x];seen={x}
    while st:
        v=st.pop()
        for a,b in es:
            for p,q in((a,b),(b,a)):
                if p==v and q in vs and q not in seen: seen.add(q);st.append(q)
    return seen==vs
def good(es):
    e2=list(es)+[(0,N-1)]
    return conn(range(N),e2) and all(conn([v for v in range(N) if v!=c],[e for e in e2 if c not in e]) for c in range(N))
def canon(es):
    best=None
    for p in itertools.permutations(range(1,N-1)):
        m=(0,)+p+(N-1,)
        c=tuple(sorted(tuple(sorted((m[a],m[b]))) for a,b in es))
        if best is None or c<best:best=c
    return best
seen=set();res=defaultdict(Counter);ex={}
it=range(1,1<<len(P)) if not sample else (random.getrandbits(len(P)) for _ in range(sample))
for mask in it:
    es=[P[i] for i in range(len(P)) if mask>>i&1]
    if len(es)>maxE or not good(es):continue
    c=canon(es)
    if c in seen:continue
    seen.add(c)
    o=subprocess.run(['./w','edges:%d:'%N+','.join('%d-%d'%e for e in c)],capture_output=True,text=True).stdout
    p=int(o.split('price=')[1].split()[0]);d=p-len(c)
    res[len(c)][d]+=1;ex.setdefault((len(c),d),c)
for e in sorted(res):print(e,dict(res[e]))
for k in sorted(ex):
    if k[1]<=0 or k[1]>=N-3:print(k,ex[k])
