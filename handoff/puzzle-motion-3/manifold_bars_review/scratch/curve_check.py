# For random stud sets in one plane: build the outer boundary curve of each hole as in repair 1 and test its claimed properties.
import random
from itertools import product
rnd = random.Random(5); total = 0; nested = 0; pinch = 0
def comps(bad):
    bad=set(bad); out=[]
    while bad:
        todo=[bad.pop()]; c=set(todo)
        while todo:
            a,b=todo.pop()
            for q in product((a-1,a,a+1),(b-1,b,b+1)):
                if q in bad: bad.remove(q); c.add(q); todo.append(q)
        out.append(c)
    return out
for trial in range(700):
    m,n = rnd.randint(9,15), rnd.randint(9,15)
    S=set()
    for _ in range(rnd.randint(1,3)):                      # king walks, some of them around a rectangle
        x,y=rnd.randint(1,m-2),rnd.randint(1,n-2)
        for _ in range(rnd.randint(4,40)):
            S.add((x,y)); dx,dy=rnd.choice(((1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1),(-1,0),(0,-1)))
            if 1<=x+dx<=m-2 and 1<=y+dy<=n-2: x+=dx; y+=dy
    if rnd.random()<.6:
        a,b=rnd.randint(1,m-7),rnd.randint(1,n-7); c,d=rnd.randint(a+5,m-2),rnd.randint(b+5,n-2)
        S={q for q in S if not (a<=q[0]<=c and b<=q[1]<=d)}
        ring=[(u,v) for u in range(a,c+1) for v in range(b,d+1) if u in (a,c) or v in (b,d)]
        gap=rnd.randint(0,4); g=rnd.randrange(len(ring)); S|=set(ring)-set(ring[g:g+gap])
        S|={(u,v) for u in range(a+2,c-1) for v in range(b+2,d-1) if rnd.random()<.4}
    holes=[c for c in comps(S) if all(0<a<m-1 and 0<b<n-1 for a,b in c)]
    curves=[]
    for c in holes:
        sq={(a+da,b+db) for a,b in c for da in (-1,0) for db in (-1,0)}   # closed squares of A by lower corner
        # W: unbounded component of the complement of the closure: flood squares outside, crossing edges and also corners not in closure
        W=set(); todo=[(-2,-2)]; W.add((-2,-2))
        while todo:
            x,y=todo.pop()
            for q in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                if -2<=q[0]<=m+1 and -2<=q[1]<=n+1 and q not in W and q not in sq: W.add(q); todo.append(q)
        # edges between W and A
        E=set()
        for x,y in W:
            for q,e in (((x+1,y),((x+1,y),(x+1,y+1))),((x-1,y),((x,y),(x,y+1))),((x,y+1),((x,y+1),(x+1,y+1))),((x,y-1),((x,y),(x+1,y)))):
                if q in sq: E.add(e)
        for e in E:
            assert e[0] not in S and e[1] not in S               # the graph lies in |R|
            # edge legal and not inside A
        def regions(E):
            reg={}; k=0
            for x in range(-3,m+3):
                for y in range(-3,n+3):
                    if (x,y) in reg: continue
                    k+=1; reg[x,y]=k; todo=[(x,y)]
                    while todo:
                        u,v=todo.pop()
                        for q,e in (((u+1,v),((u+1,v),(u+1,v+1))),((u-1,v),((u,v),(u,v+1))),((u,v+1),((u,v+1),(u+1,v+1))),((u,v-1),((u,v),(u+1,v)))):
                            if -3<=q[0]<m+3 and -3<=q[1]<n+3 and q not in reg and e not in E: reg[q]=k; todo.append(q)
            return reg
        a0=next(iter(c)); cur=set(E)
        for e in sorted(E):
            r=regions(cur-{e})
            if r[a0]!=r[-3,-3]: cur=cur-{e}
        r=regions(cur)
        deg={}
        for u,v in cur: deg[u]=deg.get(u,0)+1; deg[v]=deg.get(v,0)+1
        assert all(d==2 for d in deg.values()) and len(set(r.values()))==2   # simple closed curve
        assert all(r[q]==r[a0] for q in sq)                                  # A inside
        lo=(min(a for a,_ in c)-1,min(b for _,b in c)-1); hi=(max(a for a,_ in c)+1,max(b for _,b in c)+1)
        assert all(lo[0]<=u[0]<=hi[0] and lo[1]<=u[1]<=hi[1] for e in cur for u in e)
        inside={q for q in r if r[q]==r[a0]}
        curves.append((c,inside,(lo,hi))); total+=1
        if len(cur)<len(E): pinch+=1
    for i,(c,I,box) in enumerate(curves):
        for j,(c2,I2,box2) in enumerate(curves):
            if i!=j:
                q=next(iter(c2))
                if q in I: assert I2<I and box2!=box; nested+=1
print('holes',total,'nested pairs',nested,'outer boundary with pinch points',pinch)
