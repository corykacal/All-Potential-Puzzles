import sys, random, time
from weave import *
def comm_opts(s):
    N=len(s); pairs=[(v,s[v]) for v in range(N) if v<s[v]]
    def match(l):
        if not l: yield []; return
        a=l[0]
        for k in range(1,len(l)):
            for r in match(l[1:k]+l[k+1:]): yield [(a,l[k])]+r
    for m in match(pairs):
        for bits in product((0,1),repeat=len(m)):
            t=[0]*N
            for ((a,b),(c,d)),x in zip(m,bits):
                if x: c,d=d,c
                t[a]=c;t[c]=a;t[b]=d;t[d]=b
            yield tuple(t)
def conj_free(a,b):
    return all(a[b[v]]==b[a[v]] and a[v]!=b[v] for v in range(len(a)))
def transitive(s):
    seen={0}; st=[0]
    while st:
        v=st.pop()
        for p in s:
            if p[v] not in seen: seen.add(p[v]); st.append(p[v])
    return len(seen)==len(s[0])
def orientable(s):
    c={0:0}; st=[0]
    while st:
        v=st.pop()
        for p in s:
            x=p[v]
            if x in c:
                if c[x]==c[v]: return False
            else: c[x]=1-c[v]; st.append(x)
    return True
def find(N,rng,T):
    t0=time.time(); s5=tuple(v^1 for v in range(N)); O=list(comm_opts(s5)); cache={}
    while time.time()-t0<T:
        s1=rng.choice(O); s4=rng.choice(O)
        A=cache.setdefault(s1,list(comm_opts(s1))); B=cache.setdefault(s4,list(comm_opts(s4)))
        for s2 in rng.sample(A,min(60,len(A))):
            for s3 in B:
                if s2[s3[0]]==s3[s2[0]] and conj_free(s2,s3):
                    s=[s1,s2,s3,s4,s5]
                    if transitive(s) and not orientable(s):
                        w=walls(s,C5)
                        if w: yield s,w
def indep(nw,cr):
    # all maximal independent sets of walls
    adj={a:set() for a in range(nw)}
    for c in cr:
        a,b=tuple(c); adj[a].add(b); adj[b].add(a)
    out=set()
    def bk(R,P,X):
        if not P and not X: out.add(frozenset(R)); return
        for v in list(P):
            N=set(range(nw))-adj[v]-{v}
            bk(R|{v},P&N,X&N); P=P-{v}; X=X|{v}
    bk(set(),set(range(nw)),set())
    return [set(x) for x in out]
if __name__=='__main__':
    N=int(sys.argv[1]); seed=int(sys.argv[2]); T=float(sys.argv[3]); rng=random.Random(seed); t0=time.time(); best=None; cnt=0
    for s,(wid,side,info) in find(N,rng,T):
        cnt+=1
        cr=crossing(s,C5,wid); nw=len(info); I=indep(nw,cr)
        for tr in range(12):
            k=rng.choice((3,3,4,4,5)); parts=[rng.choice(I) for _ in range(k)]
            parts=[p for i,p in enumerate(parts) if p not in parts[:i]]
            if set().union(*parts)!=set(range(nw)): continue
            V,exp,use=model(s,C5,wid,side,parts)
            if len(V)<exp: continue
            P=closure(V,200000)
            if P is None: continue
            d=len(P)-len(V)
            if best is None or (d,len(parts),len(V))<best[0]:
                best=((d,len(parts),len(V)),s,parts,info); print(round(time.time()-t0,1),cnt,best,flush=True)
    print('surfaces',cnt,'best',best and best[0])
