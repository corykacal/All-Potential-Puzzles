import sys; sys.path.insert(0,'.')
from collections import Counter
R=["o.ooo","o...o","ooooo","o...o","ooo.o"]; n=5
S={(i,j) for i in range(n) for j in range(n) if R[i][j]=='o'}
T1=S; T2={(x,z) for z,x in S}; D=S
c=7
T1b={(c-x,-z) for x,z in T2}; T2b={(c-x,-y) for x,y in T1}; Db={(-z,-y) for y,z in D}
A,B,C=T1|T1b,T2|T2b,D|Db
def nb2(p):return[(p[0]+1,p[1]),(p[0]-1,p[1]),(p[0],p[1]+1),(p[0],p[1]-1)]
def info(S):
    V=len(S);E=sum(q in S for p in S for q in nb2(p))//2
    F=sum(all(q in S for q in((a+1,b),(a,b+1),(a+1,b+1))) for a,b in S)
    left=set(S);k=0
    while left:
        k+=1;st=[left.pop()]
        while st:
            for q in nb2(st.pop()):
                if q in left:left.remove(q);st.append(q)
    return V,E,F,k,'holes',k-(V-E+F)
print(info(A),info(B),info(C))
def draw(S):
    a0=min(a for a,b in S);a1=max(a for a,b in S);b0=min(b for a,b in S);b1=max(b for a,b in S)
    for a in range(a0,a1+1):print(''.join('o' if(a,b) in S else '#' for b in range(b0,b1+1)))
    print(a0,a1,b0,b1)
for F in(A,B,C):draw(F)
P={(x,y,z) for x,y in A for y2,z in C if y==y2 and (x,z) in B}
def nb(p):
    for i in range(3):
        for d in(-1,1):
            q=list(p);q[i]+=d;yield tuple(q)
left=set(P);comps=[]
while left:
    s=left.pop();cc={s};st=[s]
    while st:
        for b in nb(st.pop()):
            if b in left:left.remove(b);cc.add(b);st.append(b)
    comps.append(cc)
print(len(P),[ (len(c),sum(b in c for a in c for b in nb(a))//2-len(c)+1) for c in comps])
K=max(comps,key=len)
while True:
    L=[p for p in K if sum(q in K for q in nb(p))<=1]
    if not L:break
    K-=set(L)
print(len(K),Counter(sum(q in K for q in nb(p)) for p in K),[p for p in K if sum(q in K for q in nb(p))>2])
