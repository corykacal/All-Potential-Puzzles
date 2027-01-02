# OR of three with exactly three sliders and pair contacts only. x in {0,1}, y,z in {0,1,2}, off = below top
from itertools import product
def comps(S):
    S=set(S);n=0
    while S:
        n+=1;q=[S.pop()]
        while q:
            a=q.pop()
            for i in range(len(a)):
                for d in(-1,1):
                    b=a[:i]+(a[i]+d,)+a[i+1:]
                    if b in S:S.remove(b);q.append(b)
    return n
ok=lambda x,y,z:(x or (y>=1 and z>=1)) and (y,z)!=(1,1)
T=[a for a in product(range(2),range(3),range(3)) if ok(*a)]
r=lambda a:(a[0],int(a[1]==2),int(a[2]==2))
S=set(T)
for v in product((0,1),repeat=3):
    F=[a for a in T if r(a)==v]; print(v,F,comps(F))
E=set()
for a in T:
    for i in range(3):
        b=a[:i]+(a[i]+1,)+a[i+1:]
        if b in S and r(a)!=r(b): E.add((r(a),r(b)))
print(len(E),sorted(E))   # cube minus a vertex has 12-3=9 edges
