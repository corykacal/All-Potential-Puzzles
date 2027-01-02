import random,sympy,bisect
from t_rest import det
import networkx as nx
R=random.Random(5);done=0;seen={}
def grid(k,cols):
    # vertical segments pass over horizontal ones; determinant from the grid itself
    row={}
    for i,(a,b) in enumerate(cols):
        row.setdefault(a,[]).append(i);row.setdefault(b,[]).append(i)
    path=[];i,a=0,cols[0][0]
    while True:
        b=cols[i][0] if cols[i][1]==a else cols[i][1]
        path.append(('v',i,a,b));x=row[b];j=x[0] if x[1]==i else x[1];path.append(('h',b,i,j));i,a=j,b
        if i==0 and a==cols[0][0]:break
    if len(path)!=2*k:return None
    und=[];ov={}
    for s,(t,l,a,b) in enumerate(path):
        for s2,(t2,l2,a2,b2) in enumerate(path):
            if t=='h' and t2=='v' and min(a,b)<l2<max(a,b) and min(a2,b2)<l<max(a2,b2):
                und.append((s,abs(l2-a),s2,abs(l-a2)))
    und.sort();m=len(und)
    if m<2:return 1
    keys=[u[:2] for u in und];A=sympy.zeros(m,m)
    for k2,u in enumerate(und):
        A[k2,bisect.bisect(keys,u[2:])%m]+=2;A[k2,k2]-=1;A[k2,(k2+1)%m]-=1
    return abs(A[:-1,:-1].det())
while done<60:
    k=R.randint(5,7);p=list(range(k));q=list(range(k));R.shuffle(p);R.shuffle(q)
    if any(a==b for a,b in zip(p,q)):continue
    g=grid(k,list(zip(p,q)))
    if g is None or(g==1 and R.random()<.8):continue
    d=det({(i,p[i]) for i in range(k)}|{(i,q[i]) for i in range(k)},k,k)[0]
    assert d==g,(p,q,d,g);seen[int(g)]=seen.get(int(g),0)+1;done+=1
print('random grids, determinant of drawing = determinant of position loop:',seen)
