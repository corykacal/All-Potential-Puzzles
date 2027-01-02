import itertools
ok=lambda m,c:all(any(m[a]!=m[b] for a,b in p) for p in c)
orig=[((i,(i+1)%7),((i+1)%7,(i+3)%7)) for i in range(7)];rew=[((i,(i+1)%7),(i,(i+2)%7)) for i in range(7)]
M=list(itertools.product((0,1),repeat=7))
print(sum(ok(m,orig) for m in M),sum(ok(m,rew) for m in M),[m for m in M if m[2]==m[4]==0 and sum(m)<=3 and ok(m,orig[1:])])
c=[(a,b) for a in M for b in M if all(a[i]!=a[(i+1)%7] or b[(i+1)%7]!=b[(i+3)%7] for i in range(7))]
print(len(c),sum(sum(x!=y for x,y in zip(a,b))==1 for a,b in c))
