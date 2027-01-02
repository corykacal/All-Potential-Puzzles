from itertools import combinations
def search(n,need_ab=True):
    q=n//4; D={'a':0,'c':q,'b':2*q}; out=[]
    for bits in range(1,1<<n):
        S=[k for k in range(n) if bits>>k&1]; 
        if 0 not in S: continue
        C=[frozenset(d for d in D if not bits>>((D[d]-r)%n)&1) for r in range(n)]
        if any(not c for c in C): continue
        # all adjacent bites joined as slots
        def sl(r,d): x=(D[d]-r-1)%n; return bits>>x&1 and bits>>((x+1)%n)&1
        ok=True
        for I in [set('abc'),set('ac'),set('bc')]+([set('ab')] if need_ab else []):
            al=[r for r in range(n) if C[r]<=I]
            if not al: ok=False;break
            seen={al[0]};st=[al[0]]
            while st:
                r=st.pop()
                for r2,c in (((r+1)%n,r),((r-1)%n,(r-1)%n)):
                    if r2 in al and r2 not in seen and all(d in I or sl(c,d) for d in D): seen.add(r2);st.append(r2)
            if len(seen)<len(al): ok=False;break
        if ok and all(any(C[r]<={d} for r in range(n)) for d in 'abc'): out.append(S)
    return out
for n in (4,8,12):
  for ab in (True,False):
    o=search(n,ab); print(n,ab,len(o),o[:6])
