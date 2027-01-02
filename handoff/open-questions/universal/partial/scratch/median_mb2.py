import sys,random,time
sys.path.insert(0,'lab'); sys.path.insert(0,'.')
from median_bars import *
from itertools import combinations,permutations,product
def atlas(n):
    E=list(combinations(range(n),2)); idx={e:i for i,e in enumerate(E)}
    seen=set(); out=[]
    perms=[[idx[tuple(sorted((p[a],p[b])))] for a,b in E] for p in permutations(range(n))]
    for m in range(1<<len(E)):
        if m in seen: continue
        orb=set()
        bits=[i for i in range(len(E)) if m>>i&1]
        for p in perms: orb.add(sum(1<<p[i] for i in bits))
        seen|=orb; out.append([E[i] for i in bits])
    return out
def simplex(n,E):
    cons=[(i,'>',1,k,'>',1) for i,k in E]
    P=poses([1]*n,cons); at={p:i for i,p in enumerate(P)}
    S=set(P)
    adj=[{at[q] for q in steps(p,S)} for p in P]
    return adj,P
def relays(n,E):
    adj,P=simplex(n,E); H=halves(adj)
    bars=[[h if H[h]&1==0 else h^1] for h in range(0,len(H),2)]
    return adj,H,bars,fewest_relays(H,bars)
if __name__=='__main__':
    t=time.time()
    for n in range(2,7):
        c={}; ex={}
        for E in atlas(n):
            adj,H,bars,(r,side,plan)=relays(n,E)
            c[r]=c.get(r,0)+1; ex.setdefault(r,[]).append(E)
            if r:
                tops,cc=with_relays(H,bars,side,plan)
                if n<=5: assert exact(adj,H,bars,tops,cc)
        print(n,c,ex[max(ex)][:3],time.time()-t,flush=True)
