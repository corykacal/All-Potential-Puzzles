import sys,time,random
from single_piece_squares import *
from rnd import line_convex
def norm(s):
    a=min(x for x,_ in s); b=min(y for _,y in s); return frozenset((x-a,y-b) for x,y in s)
def fixed(n):
    now={frozenset([(0,0)])}
    yield 1,now
    for k in range(2,n+1):
        now={norm(s|{c}) for s in now for x,y in s for c in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)) if c not in s}
        yield k,now
def orb(s):
    for _ in range(4):
        s=norm(frozenset((-y,x) for x,y in s)); yield s
        yield norm(frozenset((-x,y) for x,y in s))
S=dict(fixed(8)); key=lambda s:tuple(sorted(s))
free={k:{min((key(t) for t in orb(s))) for s in v} for k,v in S.items()}
t=time.time()
room=box(5,5)
from collections import Counter
for total in (6,7,8,9):
    cnt=Counter(); ex=[]
    for a in range(5,total):
        for j in free[a]:
            j=frozenset(j)
            for i in S[total-a]:
                if a==total-a and key(i)<key(j): continue
                if line_convex(i) and line_convex(j): continue
                P=Puzzle(room,[j,i])
                if not P.legal: continue
                F=full(P); T=single(P)
                lf,ls=F.loops(),T.loops()
                if lf==0==ls: cnt['cut' if F.pieces()!=T.pieces() else 'ok']+=1; continue
                c=compare(P); k=('cut' if c['pieces']!=c['single_pieces'] else 'joined', 'extra' if c['extra'] else '', 'missed' if c['missed'] else '')
                cnt[k]+=1
                if c['extra'] and len(ex)<12: ex.append((sorted(j),sorted(i),c))
    print(total,dict(cnt),round(time.time()-t),flush=True)
    for e in ex: print('   ',e)
