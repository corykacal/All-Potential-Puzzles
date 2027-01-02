# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# the written procedure for boxes in which each plate is read at most twice: greedy, then rings
import random,sys
sys.argv.append('0'); N0=sys.argv[1]
src=open(sys.argv[2],encoding='utf-8').read().split("random.seed(5)")[0]
exec(src)
def solve(N,rules,s,t):
    """a list of plates to slide from s to t (bit masks), by the written proof; None if a fixed piece differs"""
    live=[c for c in rules if not any((i,not b) in c for i,b in c)]
    who=[[] for _ in range(N)]
    for r,c in enumerate(live):
        for i,b in c: who[i].append((r,b))
    line=[len(w)==2 and w[0][1]!=w[1][1] for w in who]
    bit=lambda u,i:bool(u>>i&1)
    serv=lambda u,r:[i for i,b in live[r] if bit(u,i)==b]
    can=lambda u,i:all(any(j!=i and bit(u,j)==b for j,b in live[r]) for r,b in who[i] if bit(u,i)==b)
    order=[]; u=s
    while True:
        k=next((i for i in range(N) if (u^t)>>i&1 and can(u,i)),None)
        if k is None: break
        order.append(k); u^=1<<k
    # rings left over
    D=[i for i in range(N) if (u^t)>>i&1]; rings=[]; left=set(D); star=u
    while left:
        p=min(left); ring=[]
        while p in left:
            left.discard(p); ring.append(p)
            r=next(r for r,b in who[p] if bit(star,p)==b and serv(star,r)==[p])
            p=next(q for q in D if q!=p and (r,bit(t,q)) in who[q])
        rings.append(ring)
    when={}; trips=[]
    for ring in rings:
        rods={next(r for r,b in who[p] if bit(star,p)==b):p for p in ring}
        # arrows from the ring: lines that point away from a reached rod
        seen={r:None for r in rods}; layer=list(rods); end=None
        while layer and end is None:
            nx=[]
            for r in layer:
                if r not in rods and len(serv(star,r))>1: end=(r,None); break
                z=next((i for i,b in live[r] if not line[i] and bit(star,i)!=b),None)
                if z is not None: end=(r,z); break
                for i,b in live[r]:
                    if line[i] and bit(star,i)!=b:
                        y=next(q for q,c in who[i] if q!=r)
                        if y not in seen: seen[y]=(r,i); nx.append(y)
            layer=nx
        if end is None: return None
        r,z=end; path=[] if z is None else [z]
        while seen[r] is not None: path.append(seen[r][1]); r=seen[r][0]
        path.reverse()            # from the ring outward
        cut=next((k for k,i in enumerate(path) if i in order),None)
        at=len(order)
        if cut is not None: at=order.index(path[cut]); path=path[:cut]
        # ring order: start at the rod where the path leaves; its own plate leaves first
        p=rods[r]; k=ring.index(p); 
        trips.append((at,path,ring,r,p))
    out=[]
    for k in range(len(order)+1):
        for at,path,ring,r,p in trips:
            if at==k:
                q=ring.index(p)
                # token comes in, the ring turns, the token goes back
                out+=path[::-1]; 
                back=[ring[(q-j)%len(ring)] for j in range(len(ring))]
                out+=back; out+=path
        if k<len(order): out.append(order[k])
    return out,len(D)
random.seed(11); cnt=0; bad=0; exact=0; ringcases=0; most={}
for _ in range(int(N0)):
    N=random.randint(1,8); rules=rand_inst(N); ok,lab=comps(N,rules)
    good=[x for x in range(1<<N) if ok[x]]
    if not good: continue
    s,t=random.choice(good),random.choice(good)
    res=solve(N,rules,s,t)
    if res is None: assert lab[s]!=lab[t]; continue
    way,dstar=res; u=s
    for i in way: u^=1<<i; assert ok[u],(N,rules,s,t,way)
    assert u==t; assert lab[s]==lab[t]
    d=bin(s^t).count('1')
    assert len(way)<=2*N-d or len(way)==d,(N,rules,s,t,way)
    cnt+=1; ringcases+=dstar>0
    best=dist(N,ok,s)[t]; exact+=best==len(way)
    most[N]=max(most.get(N,0),len(way)-best)
print(cnt,"with rings",ringcases,"shortest",exact,"excess",most)
