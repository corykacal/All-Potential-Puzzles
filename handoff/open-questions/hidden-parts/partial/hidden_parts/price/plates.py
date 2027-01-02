# two-place plates, silent pushes (i,b), goal plate 0 at 1, unseen. Does each start winnable => jointly winnable?
import random,sys,itertools
def test(P,L):
    N=1<<P
    st=[s for s in range(N) if L>>s&1]
    mv=[]
    for i in range(P):
        for b in (0,1):
            f={}
            for s in st:
                t=(s|1<<i) if b else (s&~(1<<i))
                f[s]=t if L>>t&1 else s
            mv.append(f)
    F={s for s in st if s&1}
    # solvable states
    good=set(F);ch=True
    while ch:
        ch=False
        for s in st:
            if s not in good and any(f[s] in good for f in mv): good.add(s);ch=True
    B=frozenset(good)
    seen={B};q=[B]
    for x in q:
        if x<=F: return None
        for f in mv:
            y=frozenset(f[s] for s in x)
            if y not in seen: seen.add(y);q.append(y)
    return sorted(B)
P=int(sys.argv[1])
bad=0;tot=0
it=range(1,1<<(1<<P)) if P<=int(sys.argv[3] if len(sys.argv)>3 else 3) else (random.getrandbits(1<<P)|(random.getrandbits(1<<P) if random.random()<.5 else 0) for _ in range(int(sys.argv[2])))
for L in it:
    tot+=1
    r=test(P,L)
    if r:
        bad+=1
        if bad<4: print(bin(L),[format(s,'0%db'%P) for s in range(1<<P) if L>>s&1],r)
print(P,tot,bad)
