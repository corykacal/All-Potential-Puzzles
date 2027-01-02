# smallest circles on which the chain rules fit one rim per wheel, two heights per bar
# seats: pair P below an odd wheel / above an even wheel, pair Q the other way round. (a,b) in P, (c,d) in Q
import itertools,sys
NEED={0:{'b','B'} ,1:set(),2:{'a'},3:set(),4:{'b'}}
# letters: a = lower wait bar A (y=2), b = lower bar B (y=0,4), A upper: x!=4, B upper: x!=0
need=[{'b','A'},{'A','B'},{'a','A','B'},{'A','B'},{'b','B'}]
def fits(sol,N,se):  # se: dict letter->seat ; is there a shift so that w=o..o+4 exact and the rest safe
    for sgn in (1,-1):
      for o in range(N):
        def see(p): 
            w=(o+sgn*p)%N
            return {l for l,s in se.items() if sol>>((s-w)%N)&1}
        if any(see(p)!=need[p] for p in range(5)): continue
        ex=[see(p) for p in range(5,N)]
        X=[i for i,e in enumerate(ex) if {'a','b'}<=e]
        if not X: continue
        if all(need[4]<=e for e in ex[:X[0]]) and all(need[0]<=e for e in ex[X[-1]+1:]): yield sgn,o
for N in range(6,25):
    found=0
    for a,b,c,d in itertools.permutations(range(N),4):
        if a!=0: continue
        g=[]
        for se in ({'a':a,'b':b,'A':c,'B':d},{'a':c,'b':d,'A':a,'B':b}):
            # build required bits for each sgn with o=0, rest free up to choice: brute over free bits
            r=None
            for sgn in (1,-1):
                val={};bad=False
                for p in range(5):
                    for l,s in se.items():
                        q=(s-sgn*p)%N; v=int(l in need[p])
                        if val.setdefault(q,v)!=v: bad=True
                if bad: continue
                sol=sum(1<<q for q in range(N) if val.get(q,1))
                if any(True for _ in fits(sol,N,se)): r=(sol,sgn);break
            if not r: break
            g.append(r)
        if len(g)==2:
            print(N,(a,b,c,d),[bin(x[0]) for x in g],g); found+=1
            if found>=5: break
    if found: break
