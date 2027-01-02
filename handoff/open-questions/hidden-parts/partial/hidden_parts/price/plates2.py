import sys,random
def test(P,L,F):
    st=[s for s in range(1<<P) if L>>s&1]
    mv=[]
    for i in range(P):
        for b in (0,1):
            f={}
            for s in st:
                t=(s|1<<i) if b else (s&~(1<<i))
                f[s]=t if L>>t&1 else s
            mv.append(f)
    F={s for s in st if F(s)}
    good=set(F);ch=True
    while ch:
        ch=False
        for s in st:
            if s not in good and any(f[s] in good for f in mv): good.add(s);ch=True
    B=frozenset(good);seen={B};q=[B]
    for x in q:
        if x<=F: return None
        for f in mv:
            y=frozenset(f[s] for s in x)
            if y not in seen: seen.add(y);q.append(y)
    return sorted(B)
if __name__=="__main__":
    P=int(sys.argv[1]);mode=sys.argv[2]
    goals={'two':lambda s:(s&3)==3,'twoA':lambda s:(s&3)==1,'or':lambda s:(s&3)!=0,'xor':lambda s:bin(s&3).count('1')==1}
    bad=0
    for L in range(1,1<<(1<<P)):
        if mode=='any':
            for G in range(1,1<<(1<<P)):
                if G&~L: continue
                r=test(P,L,lambda s:G>>s&1)
                if r: bad+=1; print(P,bin(L),bin(G),r) if bad<4 else None
        else:
            r=test(P,L,goals[mode])
            if r: bad+=1; print(bin(L),[format(s,'0%db'%P)[::-1] for s in r]) if bad<4 else None
    print(mode,bad)
    