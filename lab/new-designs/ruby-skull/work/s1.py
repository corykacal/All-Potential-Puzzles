# two rubies, two bones, lanes around. liberal model: one ruby travels one lane at a time
import sys,random,itertools
sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from collections import deque
a=48.6
# nodes
N={}
def n(name,x,y): N[name]=(x,y)
n('TL',-a,a);n('tl',-19,a);n('tr',19,a);n('TR',a,a);n('BL',-a,-a);n('bl',-19,-a);n('br',19,-a);n('BR',a,-a);n('L',-a,0);n('R',a,0)
n('EL',-19,78);n('ER',19,78)
n('oTL',-74,a);n('oL',-74,0);n('oBL',-74,-a);n('oTR',74,a);n('oR',74,0);n('oBR',74,-a)
n('cBL',-74,-74);n('uBL',-a,-74);n('ubl',-19,-74);n('ubr',19,-74);n('uBR',a,-74);n('cBR',74,-74)
ring=[('TL','tl'),('tl','tr'),('tr','TR'),('TR','R'),('R','BR'),('BR','br'),('br','bl'),('bl','BL'),('BL','L'),('L','TL')]
eyes=[('tl','EL'),('tr','ER')]
opt=[('TL','oTL'),('L','oL'),('BL','oBL'),('TR','oTR'),('R','oR'),('BR','oBR'),('oTL','oL'),('oL','oBL'),('oBL','cBL'),('cBL','uBL'),('uBL','BL'),('uBL','ubl'),('ubl','bl'),('ubl','ubr'),('ubr','br'),('ubr','uBR'),('uBR','BR'),('uBR','cBR'),('cBR','oBR'),('oBR','oR'),('oR','oTR')]
# bone A: UR,LL ; bone B: UL,LR. gate[(u,v)] : travelling u->v (towards corner) sets; v->u needs
G={}
def g(u,c,bone,inn): G[(u,c)]=('set',bone,1-inn); G[(c,u)]=('need',bone,1-inn)
g('tr','TR',0,0); g('R','TR',0,1); g('bl','BL',0,0); g('L','BL',0,1)
g('tl','TL',1,0); g('BR' and 'br','BR',1,0); g('L','TL',1,1); g('R','BR',1,1)
def adj(edges):
    A={}
    for u,v in edges: A.setdefault(u,[]).append(v);A.setdefault(v,[]).append(u)
    return A
def moves(s,A,gates=G):
    p,b=s; out=[]
    for i in (0,1):
        u=p[i]; w=p[1-i]
        for v in A[u]:
            if v==w: continue
            bb=b; t=gates.get((u,v))
            if t:
                if t[0]=='set':
                    if b[t[1]]!=t[2]:
                        bb=tuple(t[2] if k==t[1] else b[k] for k in (0,1))
                elif b[t[1]]!=t[2]: continue
            q=tuple(sorted((v,w))); out.append(((u,v),(q,bb)))
    return out
def back(A,goal_states,allstates):
    pass
def full(A):
    nodes=sorted(A); S=[(p,b) for p in itertools.combinations(nodes,2) for b in itertools.product((0,1),repeat=2)]
    rev={}
    for s in S:
        for _,t in moves(s,A): rev.setdefault(t,[]).append(s)
    far={}
    q=deque()
    for s in S:
        if s[0]==('EL','ER'): far[s]=0;q.append(s)
    while q:
        s=q.popleft()
        for t in rev.get(s,()):
            if t not in far: far[t]=far[s]+1;q.append(t)
    return S,far
def connected(A):
    st=['EL'];seen={'EL'}
    while st:
        u=st.pop()
        for v in A[u]:
            if v not in seen: seen.add(v);st.append(v)
    return len(seen)==len(A)
if __name__=="__main__":
    rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 0)
    import time;t0=time.time();res=[]
    while time.time()-t0<50:
        ed=ring+eyes
        # drop some ring lanes
        ed=[e for e in ed if e in eyes or rnd.random()<rnd.choice([1,.85])]
        ed=ed+[e for e in opt if rnd.random()<rnd.choice([.2,.4,.6])]
        # prune nothing
        A=adj(ed)
        if 'EL' not in A or not connected(A): continue
        S,far=full(A)
        if not far: continue
        m=max(far.values())
        res.append((m,-len(ed),len(S)-len(far),len(S),ed,[s for s in far if far[s]==m][:3]))
    res.sort(key=lambda r:(-r[0],-r[1]))
    print(len(res))
    for r in res[:8]: print(r[0],-r[1],'dead',r[2],'/',r[3],r[5]); print('   ',r[4])
    # by size
    for k in range(10,24):
        b=[r for r in res if -r[1]==k]
        if b: print(k,b[0][0],b[0][5][:1],b[0][2],b[0][3])
