"""Both rubies roll at once when the board is tipped. A tip is held until all is at rest, or levelled when a ruby reaches the next corner or mouth of a lane. Looks for a solution in tips."""
from solve import *
from collections import deque
D={'left':(-1,0),'right':(1,0),'up':(0,1),'down':(0,-1)}
def xy(q): (u,v,t)=q; n=math.hypot(N[v][0]-N[u][0],N[v][1]-N[u][1]); return N[u][0]+(N[v][0]-N[u][0])*t/n,N[u][1]+(N[v][1]-N[u][1])*t/n,n
def want(q,g,hold):
    u,v,t=q;x,y,n=xy(q)
    if t<=0 or t>=n:
        c=u if t<=0 else v
        if hold and c in('EL','ER'): return None
        for w in A[c]:
            if ((N[w][0]-N[c][0])*g[0]+(N[w][1]-N[c][1])*g[1])>.5: return (c,w,0.0)
        return None
    d=((N[v][0]-N[u][0])*g[0]+(N[v][1]-N[u][1])*g[1])/n
    return q if d>.5 else (v,u,n-t) if d<-.5 else None
def bump(th,P):
    """Turn bones clear of the rubies at P, or say no."""
    th=list(th)
    for _ in range(3):
        hit=False
        for k,px,py,s in pins(th):
            for x,y in P:
                d=math.hypot(px-x,py-y)
                if d>=r+rp-.02: continue
                hit=True; t=(-py/R)*(px-x)/d+(px/R)*(py-y)/d
                if abs(t)<.18: return None
                while math.hypot(s*R*math.cos(th[k])-x,s*R*math.sin(th[k])-y)<r+rp:
                    th[k]+=math.copysign(.001,t)
                    if not LIM[k][0]-2e-3<=th[k]<=LIM[k][1]+2e-3: return None
        if not hit: return th
    return None
def tip(s,g,hold,step=1.0,short=False):
    Q,th=list(s[0]),list(s[1])
    for n_ in range(600):
        go=end_=False
        for i in (0,1):
            w=want(Q[i],g,hold)
            if not w: continue
            n=xy(w)[2]; w=(w[0],w[1],min(n,w[2]+step)); P=[None,None];P[i]=xy(w)[:2];P[1-i]=xy(Q[1-i])[:2]
            if math.dist(*P)<2*r: continue
            t=bump(th,P)
            if t is None: continue
            Q[i]=w;th=t;go=True;end_=end_ or w[2]>=n-.01
        if not go: break
        if short and end_: break
    return tuple(Q),tuple(th)
def norm(s):
    o=[]
    for q in s[0]:
        x,y,n=xy(q); o.append((round(x/2),round(y/2)))
    return tuple(sorted(o)),tuple(round(t,1) for t in s[1])
def at(q,c): x,y,_=xy(q); return math.dist((x,y),N[c])<.5
def good(s): return any(at(s[0][i],'EL') and at(s[0][1-i],'ER') for i in(0,1))
def search(start,cap=40000):
    seen={norm(start)};q=deque([(start,())])
    while q and len(seen)<cap:
        s,w=q.popleft()
        for nm,g in D.items():
            for hold in ((True,False) if any(at(x,e) for x in s[0] for e in('EL','ER')) and nm=='down' else (True,)):
              for short in SHORT:
                t=tip(s,g,hold,short=short);k=norm(t)
                if k in seen: continue
                seen.add(k); w2=w+(nm+('' if hold else ' steep')+(' short' if short else ''),)
                if good(t): return w2,len(seen)
                q.append((t,w2))
    return None,len(seen)
if __name__=="__main__":
  for SHORT in ((False,),(False,True)):
    print("only full tips" if len(SHORT)==1 else "full and short tips")
    for b in ((1,1),):
        st=((('bl','br',0.0),('br','bl',0.0)),(angle(0,b[0]),angle(1,b[1])))
        w,n=search(st); print("bones",b,"tips:",w and len(w),w,"positions seen",n)
