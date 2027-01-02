import sys; sys.path.insert(0,'../lab')
import every_group_review as r
n,x,y,t,tab=r.TABLES[1]
print('X',[i+1 for i in x],'Y',[i+1 for i in y])
def cyc(p):
    seen=set(); out=[]
    for i in range(len(p)):
        if i in seen: continue
        c=[i]; seen.add(i); j=p[i]
        while j!=i: c.append(j); seen.add(j); j=p[j]
        if len(c)>1: out.append(tuple(a+1 for a in c))
    return out
print('X',cyc(x),'Y',cyc(y),'XY',cyc(r.compose(x,y)))
for k in range(0,13): print(k,cyc(r.run(x,y,k)))
n,x,y,t,tab=r.TABLES[0]
print('C2: X',cyc(x),'Y',cyc(y),'XY',cyc(r.compose(x,y)))
for k in range(0,7): print(k,cyc(r.run(x,y,k)))
