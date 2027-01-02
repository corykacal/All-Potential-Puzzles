import pickle,sys,json
from a import faces
orders,Q=pickle.load(open("un/minq_5_4.pkl","rb"))
perm={2:0,3:1,0:2,1:3}   # 3->1,4->2,1->3,2->4
def rf(f): return sum(1<<perm[b] for b in range(4) if f>>b&1)
def conv(c): return sum(1<<(rf(faces[i])-1) for i in range(15) if c>>i&1)
O=[[conv(c) for c in o] for o in orders]
pos=[{c:i for i,c in enumerate(o)} for o in O]
A=sorted(O[0])
E=3
def has(c,f): return c>>(f-1)&1
def comps(c):
    p=list(range(4))
    def r(x):
        while p[x]!=x:x=p[x]
        return x
    cyc=False
    for a in range(4):
        for b in range(a):
            if has(c,(1<<a)|(1<<b)):
                x,y=r(a),r(b)
                if x==y: cyc=True
                p[x]=y
    return [r(x) for x in range(4)],cyc
n=0
for K in A:
    for L in A:
        ok=all(p[K]<=p[L] for p in pos)
        if K&~L==0: assert ok
        elif ok:
            n+=1
            c,cyc=comps(K);d,_=comps(L)
            tri=any(has(K,f) for f in (7,11,13,14,15))
            assert has(K,3) and not has(L,3) and (K&~4)&~L==0 and not cyc and not tri and d[0]==d[1], (K,L)
print("extras",n,"all of the stated type")
json.dump(O,open("five.json","w"))
