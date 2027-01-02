import sys; sys.path.insert(0,'../lab')
import every_group_review as r
from collections import Counter
def cyc(p):
    seen=set(); out=[]
    for i in range(len(p)):
        if i in seen: continue
        c=[i]; seen.add(i); j=p[i]
        while j!=i: c.append(j); seen.add(j); j=p[j]
        if len(c)>1: out.append(tuple(a+1 for a in c))
    return out
def z(s): return tuple(int(c)-1 for c in s.split())
tabs={'Q8':("1 2 4 5 3 7 8 6","3 6 4 2 8 7 1 5",12),'D4 on 7':("1 3 2 5 6 7 4","2 4 5 1 6 3 7",80),'D4 on 8':("1 2 4 5 3 7 8 6","2 3 6 4 8 5 7 1",20),
 'D5':("1 3 4 5 2","2 4 5 1 3",50)}
for n,(x,y,T) in tabs.items():
    x=z(x); y=z(y); xy=r.compose(x,y)
    print(n,'X',cyc(x),'Y',cyc(y),'XY',cyc(xy),'Z',cyc(r.inverse(xy)))
    if n=='Q8':
        for t in range(0,13): print('  ',t,cyc(r.run(x,y,t)))
