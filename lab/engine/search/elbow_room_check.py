# Elbow Room. Second solver for both examples, with and without locks. Run: python elbow_room_check.py
# Independent solver for Elbow Room, searching FORWARD from the start (elbow2.cpp searches backward from the exit).
from collections import deque
DX=[1,0,-1,-1,0,1]; DY=[0,1,1,0,-1,-1]
def run(name,C,B,start,inn,out,lock=True):
    B=B.split(); n=len(C); idx={c:i for i,c in enumerate(C)}
    nb=[[(idx[(x+DX[d],y+DY[d])],d) for d in range(6) if (x+DX[d],y+DY[d]) in idx] for x,y in C]
    show=lambda i,o,d: B[i][(d-o)%6]=='1'
    free=lambda s,i: (not lock) or all(show(j,s[j],(d+3)%6) for j,d in nb[i])
    assert all(show(i,start[i],d) or show(j,start[j],(d+3)%6) for i in range(n) for j,d in nb[i]) # start really fits
    m0,din=inn; assert start[m0]==din
    s0=(tuple(start),m0); dist={s0:0}; par={s0:[]}; ways={s0:1}; q=deque([s0]); best=None; lay=[]
    while q:
        s=q.popleft(); o,m=s
        if best is not None and dist[s]>best: break
        if m==out[0] and o[m]==out[1]:
            best=dist[s]; lay.append(s); continue
        nxt=[]
        for i in range(n):
            if free(o,i): nxt+=[((o[:i]+(k,)+o[i+1:],m),f"turn {i} by {((k-o[i]+2)%6)-2:+d}") for k in range(6) if k!=o[i]]
        nxt+=[((o,j),f"marble {m}->{j}") for j,d in nb[m] if o[m]==d and o[j]==(d+3)%6]
        for t,mv in nxt:
            if t not in dist: dist[t]=dist[s]+1; ways[t]=0; par[t]=[(s,mv)]; q.append(t)
            if dist[t]==dist[s]+1: ways[t]+=ways[s]
    path=[]; t=lay[0]
    while par[t]: p,mv=par[t][0]; path.append(mv); t=p
    w=sum(ways[x] for x in lay); free0=sum(free(tuple(start),i) for i in range(n))
    print(name,"locks" if lock else "no locks","shortest",best,"ways",w,"wheels free at start",free0); 
    if lock: print("   "," | ".join(reversed(path)))
    # size of the whole reachable space
    if lock:
        seen={s0}; q=deque([s0]); mv=0
        while q:
            o,m=q.popleft(); nx=[]
            for i in range(n):
                if free(o,i): nx+=[(o[:i]+(k,)+o[i+1:],m) for k in range(6) if k!=o[i]]
            nx+=[(o,j) for j,d in nb[m] if o[m]==d and o[j]==(d+3)%6]; mv+=len(nx)
            for t in nx:
                if t not in seen: seen.add(t); q.append(t)
        print("    reachable states",len(seen),"moves per state",round(mv/len(seen),1))
five=[(0,0),(1,0),(0,1),(-1,1),(1,1)]; six=[(i,j) for i in range(3) for j in range(3-i)]
for L in (True,False): run("FIVE",five,"101100 101110 111000 101010 110110",[0,5,2,1,2],(4,2),(1,0),L)
for L in (True,False): run("SIX",six,"100010 100110 100001 100110 100111 110011",[1,3,0,5,5,5],(5,5),(2,1),L)
