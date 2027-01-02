from collections import deque, defaultdict
import sys
R=int(sys.argv[1]);LMAX=int(sys.argv[2])
def third(a,b): return 3-a-b
start=((2,0),(0,1),(1,0))
seen={start};q=deque([start])
def moves(w):
    L=len(w)
    for i in range(L-1):
        a,b=w[i],w[i+1]; st=(b[0]-a[0])%3; t=third(a[0],b[0]); white=st==2
        if white:
            if i>0 and i+1<L-1:
                c=-(a[1]+b[1])
                if abs(c)<=R: yield w[:i+1]+((t,c),)+w[i+1:]
            elif (i==0 or i+1==L-1) and a[1]==0 and b[1]==0: yield w[:i+1]+((t,0),)+w[i+1:]
        else:
            for c in range(-R,R+1): yield w[:i+1]+((t,c),)+w[i+1:]
    for i in range(1,L-1):
        p,v,n=w[i-1],w[i],w[i+1]
        if len({p[0],v[0],n[0]})==3:
            st=(v[0]-p[0])%3; white=st==2
            ok=True
            if white:
                ok=p[1]+v[1]+n[1]==0
                if i-1==0 or i+1==L-1: ok=ok and v[1]==0 and n[1]==0 and p[1]==0
            if ok: yield w[:i]+w[i+1:]
        elif p==n and i-1>0 and i+1<L-1: yield w[:i]+w[i+2:]
        elif p==n and p[1]==0 and v[1]==0: yield w[:i]+w[i+2:]
while q:
    w=q.popleft()
    for n in moves(w):
        if 3<=len(n)<=LMAX and n not in seen: seen.add(n);q.append(n)
d=defaultdict(set)
for w in seen: d[''.join('xyz'[t] for t,_ in w)].add(tuple(c for _,c in w[1:-1]))
for k in sorted(d,key=lambda k:(len(k),k)):
    if len(k)<=5: print(k,len(d[k]),sorted(d[k])[:60])
