# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# universal box: hidden pushes before one visible move, docks on a line
from itertools import product
from collections import deque
def ok(V,X,t):            # X = docks that are good and show the current position
    h,c,s,k=t
    if not(0<=h<=2*V-2 and 0<=s<V): return False
    if c and (h%2 or not X[h//2]): return False
    if k and not X[s]: return False
    return c+k!=0 and (c+k!=1 or (h%2==0 and G[h//2]))
def nb(t,group):
    h,c,s,k=t; out=[]
    comb=[(1,0),(-1,0),(0,1),(0,-1)]
    for dh,dc in comb: out.append((h+dh,c+dc,s,k))
    for ds,dk in comb: out.append((h,c,s+ds,k+dk))
    if group: out+= [(h,c+1,s,k-1),(h,c-1,s,k+1)]
    return [u for u in out if u[1] in(0,1) and u[3] in(0,1,2)]
def bfs(V,X,a,group):
    d={a:0};q=deque([a])
    while q:
        t=q.popleft()
        for u in nb(t,group):
            if u not in d and ok(V,X,u): d[u]=d[t]+1;q.append(u)
    return d
res={};far=0
for V in range(1,6):
    for kind in product([0,1,2,3],repeat=V):   # 0 bad, 1 good but other position, 2 shows x only, 3 shows x and y
        G=[z>0 for z in kind]; X=[z>=2 for z in kind]; Y=[z==3 for z in kind]
        if not any(X) or not any(Y): continue
        for e in range(V):
            if not X[e]: continue
            r=(2*e,1,e,2)
            for g in(0,1):
                d=bfs(V,X,r,g)
                best=min(v for t,v in d.items() if ok(V,Y,t))
                dl=min(abs(v-e) for v in range(V) if Y[v])
                res.setdefault((g,dl),set()).add(best)
                if g==0: far=max(far,max(d.values())-3*V)
print(sorted(res.items())); print('largest distance from a rest minus 3V',far)
