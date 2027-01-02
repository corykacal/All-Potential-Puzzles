# Flipside. Second solver for four boards, with random rolling. Run: python flipside_check.py
import itertools,random
# Independent re-implementation of the two-faced bridge board, written from the physical rule only.
# A rocker joins landing u to v. Its tilt is stored as "which physical end is pressed toward face B" ('u' or 'v').
# Seen from face A the end pressed toward B is LOW (flush, you can get on). Seen from face B that same end sticks up, so the OTHER end is low.
from collections import deque
import itertools, sys
def solve(R,C,lanes,holes,start,goal,tilt0):
    # lanes: dict (u,v)-> 'A','B','AB' plain open on those faces, or ('rock',name)
    def moves(st):
        (n,face),t=st; t=dict(t)
        if n in holes: yield ((n,'B' if face=='A' else 'A'),tuple(sorted(t.items()))),0,'hole'
        for (u,v),k in lanes.items():
            if n not in (u,v): continue
            o=v if n==u else u
            if isinstance(k,str):
                if face in k: yield ((o,face),tuple(sorted(t.items()))),0,'plain'
            else:
                name=k[1]; pressedB=t[name]          # physical end nearer face B
                low = pressedB if face=='A' else (v if pressedB==u else u)
                if n==low:
                    t2=dict(t); # crossing leaves the far end low as seen from this face
                    t2[name]= o if face=='A' else n
                    yield ((o,face),tuple(sorted(t2.items()))),1,name+('' if face=='A' else "'")
    s0=(start,tuple(sorted(tilt0.items()))); dist={s0:0}; ways={s0:1}; prev={}
    dq=deque([s0]); order=[]
    while dq:
        s=dq.popleft()
        for t,w,l in moves(s):
            d=dist[s]+w
            if t not in dist or d<dist[t]:
                dist[t]=d; prev[t]=(s,l)
                (dq.append if w else dq.appendleft)(t)
    g=[s for s in dist if s[0]==goal]
    if not g: return None
    b=min(g,key=dist.get); path=[]; x=b
    while x!=s0: x,l=prev[x]; path.append(l)
    return dist[b],path[::-1],len(dist)
def parse(R,C,txt):
    ends=[]
    for r in range(R):
        for c in range(C):
            if c+1<C: ends.append((r*C+c,r*C+c+1))
            if r+1<R: ends.append((r*C+c,(r+1)*C+c))
    L={}
    for (u,v),ch in zip(ends,txt):
        if ch=='#': continue
        L[(u,v)]= 'AB' if ch=='*' else ch if ch in 'AB' else ('rock',ch)
    return L
def allsettings(name,R,C,txt,holes,start,goal):
    L=parse(R,C,txt); rocks={k[1]:e for e,k in L.items() if not isinstance(k,str)}; n=R*C
    st=(start%n,'AB'[start//n]); gl=(goal%n,'AB'[goal//n]); res={}
    for bits in itertools.product((0,1),repeat=len(rocks)):
        t={nm:rocks[nm][b^1] if st[1]=='A' else rocks[nm][b] for nm,b in zip(sorted(rocks),bits)}
        r=solve(R,C,L,set(holes),st,gl,t); res[bits]=(r[0],r[2]) if r else None
    print(name,'rockers',len(rocks),'->',res)
    # how long does aimless play take: pick any legal step at random, count bridge crossings and turnovers
    worst=max((v[0],b) for b,v in res.items() if v)[1]; t0={nm:rocks[nm][b^1] for nm,b in zip(sorted(rocks),worst)}
    rnd=random.Random(1); tot=[0,0]; T=60
    for _ in range(T):
        pos=st; t=dict(t0)
        while pos!=gl:
            opts=[]; (u0,f)=pos
            if u0 in holes: opts.append(((u0,'B' if f=='A' else 'A'),None,'hole'))
            for (u,v),k in L.items():
                if u0 not in (u,v): continue
                o=v if u0==u else u
                if isinstance(k,str):
                    if f in k: opts.append(((o,f),None,'plain'))
                else:
                    pb=t[k[1]]; low=pb if f=='A' else (v if pb==u else u)
                    if u0==low: opts.append(((o,f),(k[1],o if f=='A' else u0),'rock'))
            pos2,ch,kind=rnd.choice(opts)
            if ch: t[ch[0]]=ch[1]; tot[0]+=1
            if kind=='hole': tot[1]+=1
            pos=pos2
    print('   aimless play: about %d crossings and %d turnovers'%(tot[0]/T,tot[1]/T))
allsettings('3 rockers, 2x3',2,3,'*aBAbcB',[2,4],0,5)
allsettings('2 rockers, 2x3, never stuck',2,3,'*AB*abA',[2,3],0,11)
allsettings('3 rockers, 3x3, never stuck',3,3,'*BaAB#*bAAc*',[2,4,6],0,17)
allsettings('4 rockers, 3x3, never stuck',3,3,'aABAbBcAd*BA',[0,2,4,6],0,17)
