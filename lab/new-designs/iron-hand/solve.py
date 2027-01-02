"""The hand: four fingers on one axle with room for one gap. Run: python3 solve.py  (search: python3 solve.py SEED SECONDS)
State: (a1..a4, g, t). a = angle of each finger in steps of 60 degrees, 0 folded, 3 up. g = where the gap is (0 left of the first .. 4).
t = thumb, 0 out, 1 across the front of the first two fingers. Fingers that touch are keyed by a tooth in a notch and turn as one."""
import sys, random; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit"))); sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../REPO")))
P=4
SIGNS=dict(rock=(0,0,0,0,1),scissors=(3,3,0,0,1),paper=(3,3,3,3,0),thumb_up=(0,0,0,0,0),point=(3,0,0,0,1),horns=(3,0,0,3,1),three=(3,3,3,0,0),ok=(0,3,3,3,0),pinky=(0,0,0,3,1),call=(0,0,0,3,0),hook=(3,0,0,3,0))
def moves(s,C,thumb=True):
    D,X,B=C                                                    # notches, comb lanes, the comb stands between angles B and B+1
    a,g,t=s[:4],s[4],s[5]; out=[]
    fits=lambda j:(a[j]-a[j-1]) in D[j-1]                     # joint j lies between finger j and j+1
    for side,idx in (("left",range(g)),("right",range(g,4))):  # turn all fingers on one side of the gap
        idx=list(idx)
        if not idx: continue
        for e in(-1,1):
            b=a
            while True:
                b=tuple(x+e if i in idx else x for i,x in enumerate(b))
                if any(not 0<=x<P for x in b): break
                if any(X[i]!='B' and ((b[i]-e,b[i]) in((B,B+1),(B+1,B))) and X[i]!=('L' if side=='left' else 'R') for i in idx): break   # spur meets the comb
                if thumb and t and any((a[i]==0)!=(b[i]==0) for i in(0,1)): break   # thumb holds the first two down, or keeps them up
                out.append((("turn",side,g,b[idx[0]]-a[idx[0]]),b+(g,t)))
    for e in(-1,1):                                            # slide fingers across the gap, one or more at once
        h=g
        while 0<h<4 or (h==0 and e>0) or (h==4 and e<0):
            if 0<g<4 and not fits(g): break                    # the gap closes only where the tooth meets a notch
            h+=e; out.append((("gap",g,h),a+(h,t)))
            if h in(0,4): break
    if thumb and all(a[i] in(0,P-1) for i in(0,1)): out.append((("thumb",1-t),a+(g,1-t)))
    return out
def dist_from(src,D):
    from collections import deque
    d={s:0 for s in src}; q=deque(src)
    while q:
        s=q.popleft()
        for _,u in moves(s,D):
            if u not in d: d[u]=d[s]+1; q.append(u)
    return d
def states(sign,C):
    D=C[0]
    *a,t=SIGNS[sign]; return [tuple(a)+(g,t) for g in range(5) if all(g==j or a[j]-a[j-1] in D[j-1] for j in(1,2,3))]
def legs(D,names=("rock","scissors","paper")):
    r={}
    for x in names:
        src=states(x,D)
        if not src: return None
        d=dist_from(src,D)
        for y in names:
            if x!=y: r[x,y]=min((d.get(s,999) for s in states(y,D)),default=999)
    return r,len(d)
def search(seed,T):
    import time; R=random.Random(seed); t0=time.time(); best=[]; n=0; full=[-3,-2,-1,0,1,2,3]
    while time.time()-t0<T:
        D=[frozenset(R.sample(full,R.randint(1,4))) for _ in range(3)]; n+=1
        C=(D,''.join(R.choice('LLRRB') for _ in range(4)),R.choice([0,1,2])); q=legs(C)
        if not q: continue
        r,c=q; v=[r["rock","paper"],r["rock","scissors"],r["scissors","paper"]]
        if max(v)>900: continue
        best.append((min(v)+.2*sum(v)+.5*v[0],v,c,[sorted(x) for x in D],C[1:])); best.sort(key=lambda x:-x[0]); best=best[:8]
    print(n); [print(b) for b in best]
if __name__=="__main__" and len(sys.argv)>2: search(int(sys.argv[1]),float(sys.argv[2]))
