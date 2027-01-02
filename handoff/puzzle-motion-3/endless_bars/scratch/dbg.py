import sys; sys.path.insert(0,'../lab')
import endless_bars as eb, random
rng=random.Random(5)
bad=0
for _ in range(3000):
    k=2; rows=[tuple(rng.randrange(-3,4) for _ in range(k)) for _ in range(rng.randrange(1,4))]
    st=eb.staircase(rows)
    for r in rows:
        if not eb.in_group(r,st): bad+=1; ex=(rows,st)
    # index compare
    import math
    d=0
    for i in range(len(rows)):
        for j in range(i): d=math.gcd(d,rows[i][0]*rows[j][1]-rows[i][1]*rows[j][0])
    e=abs(st[0][0]*st[1][1]) if len(st)==2 else 0
    if d!=e: bad+=1; ex=(rows,st,d,e)
print(bad, ex if bad else '')
