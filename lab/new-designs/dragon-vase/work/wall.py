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
