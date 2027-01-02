from core import *
from geo import parse
import sys, collections
def analyse(P,C=6,S=5,cap=400000,verbose=False):
    w=Kit(C,S); n=len(P)
    seats=[]
    for sh,fl in P:
        H=max(s for s,i in sh); r=[]
        for m,s0,i0 in w.placements(sh): 
            good=all(((s+s0,(i+i0)%C) in w.lane)==((s,i) in fl) for s,i in sh); r.append((m,s0,i0,good))
        seats.append(r)
    def rests(sh,s0,i0,occ):
        for db in (-1,0):
            hit=False
            for s,i in sh:
                t=s+s0-1
                if t<0 or occ&w.bit(t,i+i0+db): hit=True;break
            if not hit: return False
        return True
    from functools import lru_cache
    @lru_cache(None)
    def gets(k,s0,i0,occ): return w.free(P[k][0],s0,i0,occ) is not None
    def adds(st,careful=False):
        occ=0; used=set()
        for k,j in st: occ|=seats[k][j][0]; used.add(k)
        for k in range(n):
            if k in used: continue
            for j,(m,s0,i0,g) in enumerate(seats[k]):
                if m&occ or (careful and not g) or not rests(P[k][0],s0,i0,occ): continue
                if gets(k,s0,i0,occ): yield st|{(k,j)}
    out={}
    for careful in (False,True):
        layer={frozenset()}; layers=[1]; allst=[layer]; outdeg=[]
        for d in range(n):
            nx=set(); o=0
            for st in layer:
                for t in adds(st,careful): nx.add(t); o+=1
            outdeg.append(o/max(1,len(layer))); layers.append(len(nx)); layer=nx; allst.append(nx)
            if sum(layers)>cap: break
        wins={st for st in layer if all(seats[k][j][3] for k,j in st)} if len(layers)==n+1 else set()
        # states from which adding alone can still win
        alive=set(wins); cur=wins
        for d in range(n-1,-1,-1):
            cur={st for st in allst[d] if any(t in cur for t in adds(st,careful))}; alive|=cur
        tot=sum(map(len,allst)); out["careful" if careful else "free"]=dict(layers=layers,choices=[round(x,1) for x in outdeg],states=tot,dead=tot-len(alive),full=len(layer),wins=len(wins))
        # random building chance
        from fractions import Fraction
        prob={}
        def pr(st):
            if st in wins: return 1.0
            if st in prob: return prob[st]
            ns=list(adds(st,careful)); prob[st]=sum(map(pr,ns))/len(ns) if ns else 0.0; return prob[st]
        if len(layers)==n+1: out["careful" if careful else "free"]["random"]=pr(frozenset())
    return out
if __name__=="__main__":
    for l in open(sys.argv[1]):
        if not l.startswith("HIT ch=1"): continue
        P=[(tuple(c),frozenset(f)) for c,f in parse(l.split("|")[1])]
        w=Kit(6,5); til,keys=w.tilings(P); t=til[0]; lay,_=w.peel(t,keys)
        # last shard: how it leaves the finished wall
        last=[]
        for k in lay[0]:
            occ=w.full&~t[k][0]; sh=keys[t[k][1]][0]
            last.append(("drop" if w.straight(sh,t[k][2],t[k][3],occ) else "twist ")+"".join(w.free(sh,t[k][2],t[k][3],occ)))
        a=analyse(P)
        print(l.split("|")[1].strip()); print("  layers",lay,last)
        for k in a: print("  ",k,a[k])
