from math import gcd
P=(0,1,3,8,30)
for n in range(2,200):
    S=sorted({t%n for t in P})
    # sidon test mod n
    d={}
    ok=True
    for a in S:
        for b in S:
            if a!=b:
                k=(a-b)%n
                d[k]=d.get(k,0)+1
    sid=all(v==1 for v in d.values())
    st=[]
    for u in range(1,n):
        if gcd(u,n)>1: continue
        for v in range(n):
            if sorted({(u*t+v)%n for t in S})==S: st.append((u,v))
    if sid or len(st)>1 and n<60:
        print(n,S,'sidon' if sid else 'not sidon', 'stab',len(st), st[:6], '12->',12%n, [ (u*12+v)%n for u,v in st][:6]) if (len(st)>1 or n<40) else None
