import itertools,subprocess,sys,random
from collections import Counter,defaultdict
N=int(sys.argv[1]);maxE=int(sys.argv[2]);sample=int(sys.argv[3]);random.seed(1)
P=list(itertools.combinations(range(N),2))
def conn(vs,es):
    vs=set(vs)
    if not vs:return True
    x=next(iter(vs));st=[x];seen={x}
    while st:
        v=st.pop()
        for a,b in es:
            for p,q in((a,b),(b,a)):
                if p==v and q in vs and q not in seen: seen.add(q);st.append(q)
    return seen==vs
def two(es): return all(conn([v for v in range(N) if v!=c],[e for e in es if c not in e]) for c in range(N))
def canon(es):
    return min(tuple(sorted(tuple(sorted(((0,)+p)[i] for i in e)) for e in es)) for p in itertools.permutations(range(1,N)))
seen=set();res=defaultdict(Counter);ex={}
it=range(1,1<<len(P)) if not sample else (random.getrandbits(len(P)) for _ in range(sample))
for mask in it:
    es=[P[i] for i in range(len(P)) if mask>>i&1]
    if len(es)>maxE or not conn(range(N),es):continue
    c=canon(es)
    if c in seen:continue
    seen.add(c)
    o=subprocess.run(['./w','edges:%d:'%N+','.join('%d-%d'%e for e in c),'task=learn'],capture_output=True,text=True).stdout
    d=int(o.split('price=')[1].split()[0])-len(c)-N+2
    t=two(es);res[t][d]+=1;ex.setdefault((t,d),c)
for e in res:print('two-connected' if e else 'cut room',dict(res[e]))
for k in ex:print(k,ex[k])
