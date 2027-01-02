"""The rule of Dragon Vase and its numbers. Run: python3 solve.py (about 10 s)"""
import collections
"""Round wall of leaning diamonds. Cell (s,i): level s, lean lane i mod C.
u = (s+1,i+1) slides along the right-hand lean, v = (s+1,i) along the left-hand lean.
Angle position of a cell: theta index = 2i - s (half diamonds), height index = s."""
import random
from functools import lru_cache
class Wall:
    def __init__(w, C, S):
        w.C, w.S = C, S; w.full = (1 << C*S)-1
        w.lane = {(s, s % C) for s in range(S)}          # the channel climbs along u
    def bit(w, s, i): return 1 << (s*w.C + i % w.C)
    def mask(w, cells): 
        m = 0
        for s, i in cells: m |= w.bit(s, i)
        return m
def norm(cells):
    """cells as (s,i) with i an integer on the unrolled strip -> shape moved to s>=0, i>=0 origin"""
    s0 = min(s for s, i in cells); i0 = min(i for s, i in cells if s == s0)
    return tuple(sorted((s-s0, i-i0) for s, i in cells))
def nbrs(s, i): return [(s+1, i+1), (s+1, i), (s-1, i-1), (s-1, i)]
def bottoms(sh): S = set(sh); return [(s, i) for s, i in sh if (s-1, i-1) not in S and (s-1, i) not in S]
def tops(sh): S = set(sh); return [(s, i) for s, i in sh if (s+1, i+1) not in S and (s+1, i) not in S]
def printable(sh): return len({s for s, i in bottoms(sh)}) == 1 or len({s for s, i in tops(sh)}) == 1
def shapes(n):
    out = {((0, 0),)}
    for _ in range(n-1):
        new = set()
        for sh in out:
            for c in sh:
                for d in nbrs(*c):
                    if d not in sh: new.add(norm(sh+(d,)))
        out = new
    return sorted(out)
def span(sh):  # width in half diamonds
    x = [2*i-s for s, i in sh]; return max(x)-min(x)+2
class Kit(Wall):
    def place(w, sh, s0, i0): return [(s+s0, i+i0) for s, i in sh]
    def placements(w, sh, flags=None):
        """all seats; flags = set of cells of sh with channel, None = ignore the channel"""
        H = max(s for s, i in sh); out = []
        for s0 in range(w.S-H):
            for i0 in range(w.C):
                c = w.place(sh, s0, i0)
                m = w.mask(c)
                if bin(m).count("1") != len(sh): continue
                if flags is not None and any((((s, i % w.C) in w.lane) != ((s-s0, i-i0) in flags)) for s, i in c): continue
                out.append((m, s0, i0))
        return out
    def tilings(w, pieces, use_flags=True, cap=100000):
        """pieces: list of (shape, flags). Identical ones are treated as the same. Returns list of tuples of (piece idx, s0,i0)."""
        kinds = {}
        for k, (sh, fl) in enumerate(pieces): kinds.setdefault((sh, tuple(sorted(fl)) if use_flags else 0), []).append(k)
        keys = list(kinds); cnt = [len(kinds[k]) for k in keys]
        bycell = [[] for _ in range(w.C*w.S)]
        for q, k in enumerate(keys):
            for m, s0, i0 in w.placements(k[0], set(k[1]) if use_flags else None):
                low = (m & -m).bit_length()-1; bycell[low].append((m, q, s0, i0))
        res = []
        def rec(m, acc):
            if len(res) >= cap: return
            if m == w.full: res.append(tuple(acc)); return
            low = (~m & (m+1)).bit_length()-1
            for mm, q, s0, i0 in bycell[low]:
                if cnt[q] and not mm & m:
                    cnt[q] -= 1; acc.append((mm, q, s0, i0)); rec(m | mm, acc); acc.pop(); cnt[q] += 1
        rec(0, []); return res, keys
    def free(w, sh, s0, i0, occ):
        """can the shard at (s0,i0) leave through the rim? occ: mask of other shards. Returns shortest list of moves or None.
        Moves: R = (s+1,i+1), L = (s+1,i), and their reverses, V straight up = both at once when nothing is in the way."""
        H = w.S+1
        def ok(a, b):
            for s, i in sh:
                t = s+a
                if t < 0: return False                       # the crown below is solid
                if t < w.S and occ & w.bit(t, i+b): return False
            return True
        seen = {(s0, i0): None}; q = [(s0, i0)]
        for a, b in q:
            if a >= w.S:
                r = []; c = (a, b)
                while seen[c]: c, l = seen[c]; r.append(l)
                return r[::-1]
            for l, da, db in (("R", 1, 1), ("L", 1, 0), ("r", -1, -1), ("l", -1, 0)):
                n = (a+da, b+db)
                if n not in seen and ok(*n): seen[n] = ((a, b), l); q.append(n)
        return None
    def straight(w, sh, s0, i0, occ):
        """does it lift straight up, without any twist?"""
        for k in range(0, w.S+1):
            for s, i in sh:
                for ds, di in ((2*k+1, k), (2*k+1, k+1), (2*k+2, k+1)):
                    t = s+s0+ds
                    if t < w.S and occ & w.bit(t, i+i0+di): return False
        return True
    def peel(w, til, keys):
        """one shard at a time. returns (order of removal as lists of choices, left over)"""
        left = list(range(len(til))); layers = []
        while left:
            occ = 0
            for k in left: occ |= til[k][0]
            go = [k for k in left if w.free(keys[til[k][1]][0], til[k][2], til[k][3], occ & ~til[k][0])]
            if not go: return layers, left
            layers.append(go); left = [k for k in left if k not in go]
        return layers, left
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
def parse(t):
    """'0.0* 1.0 / ...' -> [(cells, cells with a piece of the dragon's road)]"""
    r=[]
    for q in t.split("/"):
        q=q.split()
        if q:
            c=[tuple(map(int,x.rstrip("*").split("."))) for x in q]; r.append((tuple(c),frozenset(c[k] for k in range(len(q)) if q[k].endswith("*"))))
    return r

# The six shards. "level.lane" of each diamond, a star where the dragon's road crosses it.
BREAK="0.0 0.1 1.0 1.1 2.1 / 0.0 0.1 1.0 1.1 2.2 / 0.0 1.-1 1.0 2.0 2.1 / 0.0 1.0* 1.1 2.1* 2.2 / 0.0* 1.0 2.1 3.1 4.2 / 0.0 1.0* 2.1* 3.1 4.2"
C,S=6,5
if __name__=="__main__":
    w=Kit(C,S); P=parse(BREAK)
    al,k2=w.tilings(P,False); ok=[t for t in al if not w.peel(t,k2)[1]]; bad=[t for t in al if w.peel(t,k2)[1]]
    print("ways to fill the wall, counted up to turning the vase:",len(al)//C," can be built:",len(ok)//C," fits but cannot be built:",len(bad)//C)
    til,keys=w.tilings(P); print("fillings with the dragon's road unbroken:",len(til))
    t=til[0]; lay,left=w.peel(t,keys); order=[k for l in lay for k in l][::-1]
    print("build order (shard number, level, lane), and the way each goes in from the rim (R and L: one step down the right or left lean):")
    occ=0
    for k in order:
        m,q,s0,i0=t[k]; sh=keys[q][0]
        print("  shard",q,"to",(s0,i0%C),"way in",w.free(sh,s0,i0,occ)[::-1],"straight down possible:",w.straight(sh,s0,i0,occ)); occ|=m
    b=bad[0]; print("the filling that cannot be built:",[(q,s0,i0) for m,q,s0,i0 in b])
    for k in range(len(b)):
        rest=[x for j,x in enumerate(b) if j!=k]; occ=sum(x[0] for x in rest)
        print("   without shard",b[k][1],": the others can be built",not w.peel(rest,k2)[1],", it can then enter",w.free(k2[b[k][1]][0],b[k][2],b[k][3],occ) is not None)
    a=analyse(P)
    for k,name in (("free","any resting seat"),("careful","only seats that keep the dragon's road whole")):
        r=a[k]; print(name+":",r)
        if r["random"]: print("   one random builder in",round(1/r["random"]),"succeeds")
