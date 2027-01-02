# Bearings. Second solver for the example maze, printed in the file. Run: python bearings_check.py
# Independent check of one printed BEARINGS maze (N=12, R=5). Exact expected cost when the rotation of the map is unknown.
import heapq, random
A='''+--+  +--+--+--+--+--+--+--+--+--+--+
|        |  |  |     |              |
+--+--+  +  +  +--+  +  +  +--+--+  +
   |  |  |           |  |     |      
+  +  +  +  +--+--+--+  +  +  +--+--+
      |     |           |     |      
+--+  +--+  +--+--+--+--+--+--+--+--+
|     |     |     |     |     |     |
+  +--+  +--+  +--+  +--+  +--+  +--+
                                     
+--+--+--+--+--+--+--+--+--+--+--+--+'''.split('\n')
A=[a.ljust(37) for a in A]; N=12; R=5
def openp(r,c,d):
    c%=N
    if d=='L': return A[2*r+1][3*c]==' '
    if d=='R': return A[2*r+1][3*((c+1)%N)]==' '
    if d=='U': return A[2*r][3*c+1]==' '
    if d=='D': return A[2*r+2][3*c+1]==' '
DV={'L':(0,-1),'R':(0,1),'U':(-1,0),'D':(1,0)}
for r in range(R):                                    # walls must agree from both sides
    for c in range(N): assert openp(r,c,'R')==openp(r,c+1,'L')
exits=[c for c in range(N) if openp(0,c,'U')]
# aligned map: plain shortest path, last move = lifting out
dist={};q=[(0,c) for c in exits]
for x in q: dist[x]=1
for r,c in q:
    for d,(a,b) in DV.items():
        if (r+a>=0) and openp(r,c,d) and (r+a,(c+b)%N) not in dist: dist[r+a,(c+b)%N]=dist[r,c]+1;q.append((r+a,(c+b)%N))
print("exit columns",exits,"cells connected",len(dist),"of",N*R,"| aligned map from ring road: mean %.1f max %d"%(sum(dist[R-1,c] for c in range(N))/N,max(dist[R-1,c] for c in range(N))))
# lost: subset H of possible true start columns; position = (row, shift). value = total expected cost * |H|
V={}
for m in sorted(range(1,1<<N),key=lambda m:bin(m).count('1')):
    H=[i for i in range(N) if m>>i&1]; n=len(H); best={};pq=[];back={}
    for r in range(R):
        for s in range(N):
            for d,(a,b) in DV.items():
                ok=0
                for i in H:
                    if openp(r,i+s,d): ok|=1<<i
                no=m&~ok
                if ok==0: continue                                              # certain bump teaches nothing
                if r==0 and d=='U': tgt=n+(V[no][0,s] if no else 0)            # those at the exit have won
                elif no==0: back.setdefault((r+a,(s+b)%N),[]).append((r,s)); continue
                else: tgt=n+V[ok][r+a,(s+b)%N]+V[no][r,s]
                heapq.heappush(pq,(tgt,(r,s)))
    while pq:
        v,x=heapq.heappop(pq)
        if x in best: continue
        best[x]=v
        for y in back.get(x,[]):
            if y not in best: heapq.heappush(pq,(v+n,y))
    V[m]=best
print("lost, with the map: expected %.1f moves (bumps count)"%(V[(1<<N)-1][R-1,0]/N))
# no map, perfect memory: walk to the nearest cell that has an untested side
rnd=random.Random(1);tot=0;runs=400
for _ in range(runs):
    r,c=R-1,rnd.randrange(N);known={};n=0;won=False
    while not won:
        seen={(r,c):None};q=[(r,c)];goal=None
        for x in q:
            un=[d for d in DV if (x,d) not in known and not(x[0]==R-1 and d=='D')]
            if un: goal=(x,rnd.choice(un));break
            for d,(a,b) in DV.items():
                if known.get((x,d)):
                    y=(x[0]+a,(x[1]+b)%N)
                    if y not in seen: seen[y]=x;q.append(y)
        x,d=goal;p=x
        while seen[p] is not None:n+=1;p=seen[p]
        r,c=x;n+=1;o=openp(r,c,d);known[x,d]=o
        if r==0 and d=='U' and o: won=True;break
        y=(r+DV[d][0],(c+DV[d][1])%N)
        if 0<=y[0]: known[y,{'L':'R','R':'L','U':'D','D':'U'}[d]]=o
        if o:r,c=y
    tot+=n
print("no map, perfect memory: %.0f moves"%(tot/runs))
