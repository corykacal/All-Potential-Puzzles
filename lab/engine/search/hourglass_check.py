# Hourglass. Second solver, in millimetres, for the example board. Run: python hourglass_check.py
# Independent check of the chosen HOURGLASS board in millimetres (not on a lattice): wheels 6 mm thick every 26 mm, teeth 5 mm tall on a 6.5 mm raster, bar travel 13 mm.
# Bars fall in 0.5 mm steps until a tooth lands on solid rim or the bar hits its end stop.  Poses: v (upright), ^ (upside down), - (on its side: nothing moves by itself).
# Fast hands: while a wheel is being twisted past a click, any subset of bars and the marble may fail to drop; they all drop when the wheel stops.
import collections, itertools, time
rims=['u-uuuuuu-','u-uu-uu--','uu-uuuu-u']; combs=['T.T.T....TT','TT....TT..T','.T.TTT....T']; holes=[2,2,7]
STEP=6.5; PITCH=26.0; TW=2.5; WD=3.0; B=3; Q=9; m=n=3; H=int((B-1)*STEP*2)   # offsets in half millimetres 0..H
teeth=[[STEP*(c-(B-1)) for c,x in enumerate(combs[j]) if x=='T'] for j in range(n)]
inside=[[[any(abs(t+o/2-PITCH*i)<TW+WD-1e-9 for t in teeth[j]) for o in range(H+1)] for j in range(n)] for i in range(m)]
notch=[[[rims[i][(3*j-t)%Q]=='u' for t in range(Q)] for j in range(n)] for i in range(m)]
def ok(th,j,o): return all((not inside[i][j][o]) or notch[i][j][th[i]] for i in range(m))
def fall(th,j,o,g):
    if g=='-': return o
    d=1 if g=='v' else -1
    while 0<=o+d<=H and ok(th,j,o+d): o+=d
    return o
def drop(th,k,g):
    if g=='v':
        while k<m and th[k]==holes[k]: k+=1
    elif g=='^':
        while k>0 and th[k-1]==holes[k-1]: k-=1
    return k
def nb(s,tricks):
    th,b,k,g=s
    for g2 in ('v^-' if tricks else 'v^'):
        if g2!=g: yield (th,tuple(fall(th,j,b[j],g2) for j in range(n)),drop(th,k,g2),g2)
    for i in range(m):
        for d in (1,-1):
            subs={(b,k)}; t=th[i]
            for _ in range(Q-1):
                t=(t+d)%Q; th2=th[:i]+(t,)+th[i+1:]; new=set()
                for bb,kk in subs:
                    if any(inside[i][j][bb[j]] and not notch[i][j][t] for j in range(n)): continue
                    # the wheel must also be able to LEAVE its old click: a tooth standing in a notch only lets it move if the next place is a notch too (checked above)
                    f=tuple(fall(th2,j,bb[j],g) for j in range(n)); fk=drop(th2,kk,g)
                    yield (th2,f,fk,g)
                    if tricks:
                        for pick in itertools.product(*[{bb[j],f[j]} for j in range(n)]): 
                            for q in {kk,fk}: new.add((pick,q))
                    else: new.add((f,fk))
                subs=new
                if not subs: break
def bfs(tricks):
    th=(0,0,0); s0=(th,tuple(fall(th,j,0,'v') for j in range(n)),0,'v'); D={s0:0}; q=collections.deque([s0]); best=None; back=collections.defaultdict(list)
    while q:
        s=q.popleft()
        if s[2]==m and best is None: best=D[s]
        for t in set(nb(s,tricks)):
            back[t].append(s)
            if t not in D: D[t]=D[s]+1; q.append(t)
    def co(goal):
        W={s for s in D if s[2]==goal}; st=list(W)
        while st:
            for p in back[st.pop()]:
                if p not in W: W.add(p); st.append(p)
        return len(D)-len(W)
    return best,len(D),max(D.values()),co(m),co(0)
for tr in (False,True):
    t0=time.time(); a=bfs(tr); print('tricks' if tr else 'plain hands','| fewest moves',a[0],'| positions',a[1],'| farthest',a[2],'| positions that can never win',a[3],'| that can never come home',a[4],'|',round(time.time()-t0,1),'s')
