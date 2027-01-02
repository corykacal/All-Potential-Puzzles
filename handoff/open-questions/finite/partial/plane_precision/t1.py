from plane_margin import *
for r in range(6,16):
    e=exponent(r)
    for m in range(1,8):
        p=m**e
        if p>260: break
        M,rows,caps=build(r,p)
        n,F,N=supports(p)
        assert len(rows)==r and M==m
        assert all(sum(w[i] for i in f)<=c for f in F for w,c in zip(rows,caps))
        assert all(any(sum(w[i] for i in x)>c for w,c in zip(rows,caps)) for x in N)
        assert max(map(max,rows))<=4*e*m and min(map(min,rows))>=0
        d=margin(p,rows); assert d>=Fr(1,8*e*m); print(r,e,m,p,d,end=' | ')
    print()
for r,p in ((6,2),(6,4),(7,3),(8,4),(9,4),(11,4)): print(r,p,check_all(p,build(r,p)[1],build(r,p)[2]))
