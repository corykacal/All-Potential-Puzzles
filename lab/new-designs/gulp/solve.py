"""Gulp: count the ways to pack the chest, and the ways the jaw can really shut.
Cells: x = 0..4 across, y = 0..2 from the hinge to the mouth, z = 0 floor layer, 1 top layer.
Run: python3 -B solve.py"""
import sys, itertools, random
import numpy as np
W, D, H = 5, 3, 2
cid = lambda x, y, z: x+W*(y+D*z)
bit = lambda x, y, z: 1 << cid(x, y, z)
TONGUE = bit(2, 1, 0) | bit(2, 2, 0)            # floor lane that the tongue fills when it is in
FULL = (1 << W*D*H)-1
# cells of each treasure, and which cells are cups that open upward when it stands as listed
PIECES = {
 "crown":   ([(0,0,0),(1,0,0),(0,1,0),(1,1,0)], [0,1,2,3]),
 "trophy":  ([(1,0,0),(0,0,1),(1,0,1),(2,0,1)], [2]),
 "key":     ([(0,0,0),(1,0,0),(2,0,0),(3,0,0),(3,1,0)], []),
 "bars":    ([(0,0,0),(1,0,0),(0,0,1),(0,1,1)], []),
 "lamp":    ([(0,0,0),(1,0,0),(1,0,1),(2,0,1)], []),
 "crystal": ([(0,0,0),(0,0,1)], []),
}
def turns():
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1, -1), repeat=3):
            M = np.zeros((3, 3), int)
            for k in range(3): M[k, p[k]] = s[k]
            if round(np.linalg.det(M)) == 1: yield M
ROT = list(turns())
def poses(name, region):
    """All ways one treasure can sit in the chest: (cells, open cups, rotation, shift)."""
    cells, cups = PIECES[name]; c = np.array(cells); out = {}
    for M in ROT:
        q = c @ M.T; lo = q.min(0); q = q-lo; hi = q.max(0); up = M[2, 2] == 1
        for t in itertools.product(*(range(n-h) for n, h in zip((W, D, H), hi))):
            bs = [bit(*(r+t)) for r in q]; m = sum(bs)
            if m & ~region: continue
            h = sum(bs[i] for i in cups) if up else 0
            out.setdefault((m, h), (M, np.array(t)-lo))
    return [(m, h, *v) for (m, h), v in out.items()]
def packings(names, region):
    P = {n: poses(n, region) for n in names}; order = sorted(names, key=lambda n: len(P[n])); found = []
    def rec(k, occ, cup, lists, pick):
        if k == len(order): found.append((occ, cup, tuple(pick))); return
        for i, m, h in lists[0]:
            rest = [[q for q in L if not q[1] & m] for L in lists[1:]]
            if all(rest): rec(k+1, occ | m, cup | h, rest, pick+[i])
    rec(0, 0, 0, [[(i, p[0], p[1]) for i, p in enumerate(P[n])] for n in order], [])
    return order, P, found
# ---- fangs. "L21" is a long fang over x=2, y=1. "s" is a short one.
def fang(f):
    """end: cells that must be empty when shut. cup: may be empty or a cup. arc: cells it crosses only on the way down."""
    k, x, y = f[0], int(f[1]), int(f[2]); top, low = bit(x, y, 1), bit(x, y, 0)
    if k == "s": return (top, 0, 0) if y == 0 else (0, top, 0)
    arc = {0: bit(x, 1, 1), 1: bit(x, 2, 1), 2: 0}[y]
    return top, low, arc
def loadable(masks):
    """Can the treasures be lowered in from above one at a time? Returns an order, or None."""
    left, out = dict(masks), []
    while left:
        for n, m in left.items():           # last one in must have nothing above it
            above = (m & ((1 << W*D)-1)) << W*D
            if not any(above & q for k, q in left.items() if k != n): out.append(n); del left[n]; break
        else: return None
    return out[::-1]
def show(masks, region=FULL & ~TONGUE):
    sym = {"crown": "C", "trophy": "T", "key": "K", "bars": "B", "lamp": "L", "crystal": "G"}; rows = []
    for z in (1, 0):
        rows.append("top  " if z else "floor")
        for y in range(D): rows.append("  "+" ".join(next((sym[n] for n, m in masks.items() if m & bit(x, y, z)), "t" if bit(x, y, z) & ~region else ".") for x in range(W))+("   hinge side" if y == 0 else "   mouth" if y == D-1 else ""))
    return "\n".join(rows)
class Box:
    def __init__(s, names=tuple(PIECES), region=FULL & ~TONGUE):
        s.region = region; s.order, s.P, s.all = packings(names, region)
        s.E = np.array([region & ~o for o, _, _ in s.all], "u4"); s.C = np.array([c for _, c, _ in s.all], "u4")
        s.cache = {}
    def ok(s, f, swing):
        if (f, swing) not in s.cache:
            e, c, a = fang(f)
            if (e | c | a) & ~s.region and f[0] == "L": r = np.zeros(len(s.E), bool)
            else:
                r = ((s.E & e) == e) & (((s.E | s.C) & c) == c)
                if swing: r &= (s.E & a) == a
            s.cache[f, swing] = r
        return s.cache[f, swing]
    def fits(s, fs, swing=True):
        r = np.ones(len(s.E), bool)
        for f in fs: r &= s.ok(f, swing)
        return r
    def masks(s, i): return {n: s.P[n][k][0] for n, k in zip(s.order, s.all[i][2])}
    def sit(s, i): return {n: s.P[n][k] for n, k in zip(s.order, s.all[i][2])}
if __name__ == "__main__":
    b = Box(); print("packings of the six treasures beside the tongue:", len(b.all))
    load = np.array([loadable(b.masks(i)) is not None for i in range(len(b.all))]); print("of these can be lowered in from above:", load.sum())
    import pickle; pickle.dump(load, open("/tmp/load15.pkl", "wb"))
