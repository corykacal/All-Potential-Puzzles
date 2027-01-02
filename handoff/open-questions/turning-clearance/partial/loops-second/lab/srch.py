import sys,time
from single_piece_squares import *
U=solid('#.#/###')
def grow(start,m):
    now={start}
    for _ in range(m):
        nxt=set()
        for r in now:
            for x,y in r:
                for c in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                    if c not in r: nxt.add(r|{c})
        now=nxt
        yield now
def mir(r):
    hi=max(x for x,_ in r); lo=min(x for x,_ in r)
    return frozenset((-x,y) for x,y in r)
def norm(r):
    a=min(x for x,_ in r); b=min(y for _,y in r)
    return tuple(sorted((x-a,y-b) for x,y in r))
start=frozenset(product(range(4),range(2)))
t=time.time(); got={'extra':0,'missed':0}
for m,rooms in enumerate(grow(start,int(sys.argv[1])),1):
    seen=set(); cnt={}
    for r in rooms:
        k=min(norm(r),norm(mir(r)))
        if k in seen: continue
        seen.add(k)
        P=Puzzle(r,[U,box(1,1)])
        F=full(P)
        S=single(P)
        if F.pieces()!=S.pieces(): cnt['cut']=cnt.get('cut',0)+1; continue
        if S.loops()==0 and F.loops()==0: cnt['ok']=cnt.get('ok',0)+1; continue
        c=compare(P)
        for w in ('extra','missed'):
            if c[w]:
                cnt[w]=cnt.get(w,0)+1
                if cnt[w]<=3: print(8+m,w,k,c)
    print(8+m,len(seen),cnt,round(time.time()-t))
