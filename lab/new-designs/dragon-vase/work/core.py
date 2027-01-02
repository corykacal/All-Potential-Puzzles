from wall import *
import sys, time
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
def random_cut(w, sizes, rnd, maxspan):
    """random partition of the wall into connected shards"""
    for _ in range(200):
        m = 0; out = []; ok = True
        for n in sizes:
            low = (~m & (m+1)).bit_length()-1; s, i = divmod(low, w.C)
            sh = [(s, i)]; mm = m | 1 << low
            while len(sh) < n:
                cand = [d for c in sh for d in nbrs(*c) if 0 <= d[0] < w.S and not mm & w.bit(*d)]
                if not cand: ok = False; break
                d = rnd.choice(cand); sh.append(d); mm |= w.bit(*d)
            if not ok: break
            t = norm(sh)
            if span(t) > maxspan or not printable(t): ok = False; break
            s0 = min(s for s, i in sh); i0 = min(i for s, i in sh if s == s0)
            fl = frozenset((s-s0, i-i0) for s, i in sh if (s, i % w.C) in w.lane)
            out.append((t, fl)); m = mm
        if ok and m == w.full: return out
    return None
