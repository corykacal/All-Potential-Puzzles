# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path[:0]=['lab',sys.argv[1]]
from mini import *; from walk import *
which,T,seed=sys.argv[2],float(sys.argv[3]),int(sys.argv[4])
def frombox(b):
    return b.coded,len(b.plates),b.graph,{s:b.read({p:s>>i&1 for i,p in enumerate(b.plates)}) for s in b.legal()},b.plates
def wolf_graph():
    safe=lambda p: p[0]==p[2] or (p[1]!=p[2] and p[2]!=p[3])
    def st(p):
        for i in range(4):
            if p[i]==p[0]:
                q=list(p); q[0]^=1
                if i: q[i]^=1
                if safe(q): yield tuple(q)
    return grow([(0,0,0,0)],st)
if which.startswith('wolf'):
    g=wolf_graph()
    # 4 plates h W G C ; h=0: crossing with load phases
    def read(s,nm):
        v={p:s>>i&1 for i,p in enumerate(nm)}
        w,G,c=v['w'],v['g'],v['c']
        if v['h']: return {(0,0,0):(0,0,0,0),(0,1,0):(1,0,1,0),(1,0,1):(0,1,0,1),(1,1,1):(1,1,1,1)}[(w,G,c)]
        f={(0,1,0):0,(1,1,0):1,(1,0,0):0,(1,0,1):1,(0,0,1):0,(0,1,1):1}[(w,G,c)]
        return (f,w,G,c)
    nm='h w g c x y'.split(); rs=['x h w g','-x h c h','y h -w -g','-y h -c h','-h w -c','-h -w c']
    if which=='wolf5': # one helper for both
        nm='h w g c x'.split(); rs=['x h w g','-x h c','x h -w -g','-x h -c','-h w -c','-h -w c']
        rs=['x h w g']
    rs=[dict((nm.index(l.lstrip('-')),0 if l[0]=='-' else 1) for l in r.split()) for r in rs]
    rs=[tuple(r.items()) for r in rs]
    # rules with 4 literals: x h w g is one too long -> w|g|c|h = (w g x)(-x c h)
    P=lambda t:[tuple((nm.index(l.lstrip('-')),0 if l[0]=='-' else 1) for l in r.split()) for r in t]
    rs=P(['w g x','-x c h','-w -g y','-y -c h','-h w -c','-h -w c'])
    n=len(nm); old={}
    L=[s for s in range(1<<n) if all(any((s>>i&1)==v for i,v in r) for r in rs)]
    old={s:read(s,nm) for s in L}
    data=(rs,n,g,old,nm)
elif which=='y':
    def st(p):
        for i in (0,1):
            for q in ((1,2,3) if p[i]==0 else (0,)):
                if q!=p[1-i]: yield (q,p[1]) if i==0 else (p[0],q)
    g=grow([(1,2)],st); cyc=[(1,2)]
    while len(cyc)<12: cyc.append(next(q for q in sorted(g[cyc[-1]]) if q not in cyc))
    import random as R; R.seed(seed)
    n=5+(seed%3==2)
    # induced 12-cycle in Q5/Q6 by random dfs
    best=None
    def dfs(path):
        if len(path)==12: return path if bin(path[-1]^path[0]).count('1')==1 else None
        o=list(range(n)); R.shuffle(o)
        for i in o:
            t=path[-1]^(1<<i)
            if any(bin(t^u).count('1')==1 for u in path[1 if len(path)==11 else 0:-1]) or t in path: continue
            r=dfs(path+[t])
            if r: return r
    data=None
    for _ in range(3000):
        c=dfs([0]); r=cover(set(c),n,5)
        if r and (best is None or len(r[0])<len(best[0])): best=(r[0],c)
    if best is None: print('none'); sys.exit()
    print('coil',n,len(best[0]))
    data=(best[0],n,g,dict(zip(best[1],cyc)),list('abcdef')[:n])
elif which=='r3': data=frombox(rings(3,'r3'))
elif which=='r4': data=frombox(rings(4,'r4'))
elif which=='r5': data=frombox(rings(5,'r5'))
elif which=='h2': data=frombox(hanoi(2))
elif which=='h3':
    b=hanoi(3); r=cover(b.legal(),8)[0]; d=frombox(b); data=(r,)+d[1:]
elif which=='s22': data=frombox(slide22())
best,tries,acc=walk(*data[:4],T,seed,cost=lambda r:(len(r),sum(map(len,r))))
used={i for r in best for i,_ in r}
print(which,seed,'plates',data[1],'rules',len(data[0]),'->',len(best),'used',len(used),'tries',tries,acc,show(best,data[4]))
