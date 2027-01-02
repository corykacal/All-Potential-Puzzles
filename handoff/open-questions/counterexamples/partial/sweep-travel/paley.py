from itertools import permutations, product
X=[[4,6,0,2,5,1,3],[5,2,4,1,6,0,3],[2,4,5,6,1,3,0]];arr=[0,1,0,1,1,1,2];L=['212','202','221','200','020','220','100']
out=[sorted((i+d)%7 for d in(1,2,4)) for i in range(7)]
ok=all(sorted(x)==list(range(7)) for x in X)
sgn=[set() for _ in range(7)]
for i in range(7):
    s=set()
    for j,c in zip(out[i],L[i]):
        c=int(c); ok&=c!=arr[i] and c!=arr[j]; s.add((c,X[c][j]>X[c][i])); sgn[j].add(X[arr[j]][j]>X[arr[j]][i])
    ok&=len(s)==3
ok&=all(len(s)==1 for s in sgn)
print('table',ok)
# two acyclic classes
def acyc(S):
    S=set(S)
    while S:
        k=[v for v in S if not any(w in S for w in out[v])]
        if not k: return False
        S-=set(k)
    return True
print('two acyclic classes exist',any(acyc([i for i in range(7) if m>>i&1]) and acyc([i for i in range(7) if not m>>i&1]) for m in range(128)))
good=0
for m in range(128):
    cross=[[j for j in out[i] if (m>>i^m>>j)&1] for i in range(7)]
    if max(map(len,cross))>2: continue
    two=[(i,*c) for i,c in enumerate(cross) if len(c)==2]
    for p in permutations(range(7)):
        if all((p[a]-p[i])*(p[b]-p[i])<0 for i,a,b in two): good+=1;break
print('partitions passing the X test',good)
