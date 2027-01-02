# Tumble from the README rule. Cells of a shaft from the foot up: below cells, bar cell, above cells.
from collections import deque
def run(below,above,blank):
    n=below+1+above
    # state: shafts (two tuples of length n without bar cell), bays (2), bar L/R, down 0..3 ; last fall is visible in positions
    T=2*below
    sh=tuple(tuple(list(range(1+i*below,1+(i+1)*below))+[0]*above) for i in (0,1))
    start=(sh,(T+1 if blank else 0,0),1,0)
    def face(bar,i): # bay facing shaft i: right: bay i ; left: shaft 0 sees bay 1, shaft 1 sees the block
        return i if bar else (1 if i==0 else None)
    def turn(s,w):
        sh,bay,bar,down=s; down=(down+(1 if w else 3))%4   # 1 = left side down
        if down%2: return (sh,bay,0 if down==1 else 1,down)
        sh=[list(x) for x in sh]; bay=list(bay)
        for i in (0,1):
            k=face(bar,i)
            if k is None:
                lo,hi=sh[i][:below],sh[i][below:]
                def settle(v): 
                    f=[x for x in v if x]; z=[0]*(len(v)-len(f)); return f+z if down==0 else z+f
                sh[i]=settle(lo)+settle(hi)
            else:
                v=sh[i][:below]+[bay[k]]+sh[i][below:]; f=[x for x in v if x]; z=[0]*(n-len(f)); v=f+z if down==0 else z+f
                sh[i]=v[:below]+v[below+1:]; bay[k]=v[below]
        return (tuple(map(tuple,sh)),tuple(bay),bar,down)
    won=lambda s:s[3]==0 and all(s[0][i][:below]==tuple(range(1+i*below,1+(i+1)*below)) for i in (0,1))
    seen={start}; q=deque([start]); rev={start:[]}
    while q:
        s=q.popleft()
        for w in (0,1):
            t=turn(s,w)
            if t not in seen: seen.add(t); q.append(t); rev[t]=[]
            rev[t].append(s)
    d={s:0 for s in seen if won(s)}; q=deque(d)
    while q:
        s=q.popleft()
        for t in rev[s]:
            if t not in d: d[t]=d[s]+1; q.append(t)
    print(below,above,blank,"positions",len(seen),"can finish",len(d),"worst",max(d.values()),"winning",sum(v==0 for v in d.values()))
run(2,1,0); run(2,1,1); run(3,1,0)
