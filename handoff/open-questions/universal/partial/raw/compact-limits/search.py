"""Scratch: machines with few hidden pieces for every set of legal settings of four switches."""
import itertools, sys, time
from functools import lru_cache

n = 4
NV = 1 << n

def proj(x, tau):
    v = 0
    for t, i in enumerate(tau):
        v |= ((x >> i) & 1) << t
    return v

TAU = {k: list(itertools.combinations(range(n), k)) for k in (1, 2, 3)}

def closure(S, k):
    allowed = [set(proj(s, t) for s in S) for t in TAU[k]]
    return frozenset(z for z in range(NV) if all(proj(z, t) in a for t, a in zip(TAU[k], allowed)))

def tomask(S):
    m = 0
    for x in S: m |= 1 << x
    return m

# symmetry group of Q_4: permutations and flips
def sym_maps():
    maps = []
    for perm in itertools.permutations(range(n)):
        for flip in range(NV):
            table = []
            for x in range(NV):
                y = 0
                for i in range(n):
                    y |= ((x >> i) & 1) << perm[i]
                table.append(y ^ flip)
            maps.append(table)
    return maps
MAPS = sym_maps()

def canon(S):
    return min(tomask(t[x] for x in S) for t in MAPS)

def popc(x): return bin(x).count('1')

def comps(S, N):
    S = set(S); seen = {}; c = 0
    for s in S:
        if s in seen: continue
        stack = [s]; seen[s] = c
        while stack:
            u = stack.pop()
            for i in range(N):
                v = u ^ (1 << i)
                if v in S and v not in seen:
                    seen[v] = c; stack.append(v)
        c += 1
    return seen, c

def dist(S, a, N):
    d = {a: 0}; q = [a]
    for u in q:
        for i in range(N):
            v = u ^ (1 << i)
            if v in S and v not in d:
                d[v] = d[u] + 1; q.append(v)
    return d

def faces(S, N):
    """All faces (y, f) of Q_N with every corner in S. f = free mask."""
    S = set(S); out = []
    for f in range(1 << N):
        subs = [s for s in range(1 << N) if s & ~f == 0]
        for y in range(1 << N):
            if y & f: continue
            if all((y | s) in S for s in subs):
                out.append((y, f))
    return out

def betti(S, N):
    F = faces(S, N)
    bydim = {}
    for (y, f) in F:
        bydim.setdefault(popc(f), []).append((y, f))
    idx = {d: {fc: i for i, fc in enumerate(L)} for d, L in bydim.items()}
    maxd = max(bydim) if bydim else -1
    ranks = {}
    for d in range(1, maxd + 1):
        rows = []
        for (y, f) in bydim.get(d, []):
            r = 0
            for i in range(N):
                if f >> i & 1:
                    g = f & ~(1 << i)
                    r ^= 1 << idx[d - 1][(y, g)]
                    r ^= 1 << idx[d - 1][(y | (1 << i), g)]
            rows.append(r)
        ranks[d] = gf2rank(rows)
    b = []
    for d in range(0, maxd + 1):
        cnt = len(bydim.get(d, []))
        b.append(cnt - ranks.get(d, 0) - ranks.get(d + 1, 0))
    return tuple(b)

def gf2rank(rows):
    rows = [r for r in rows if r]
    rank = 0
    basis = {}
    for r in rows:
        while r:
            hb = r.bit_length() - 1
            if hb in basis:
                r ^= basis[hb]
            else:
                basis[hb] = r; rank += 1; break
    return rank

def sub_corners(y, f):
    return [y | s for s in range(NV) if s & ~f == 0]

class Machine:
    """levels: dict hidden value g -> frozenset of visible settings A_g."""
    def __init__(self, R, levels, h):
        self.R = frozenset(R); self.h = h; self.levels = levels
        self.L = frozenset(x | (g << n) for g, A in levels.items() for x in A)
        self.N = n + h

    def fiber(self, x):
        return [g for g, A in self.levels.items() if x in A]

    def C(self):
        # fibers connected by hidden moves, and every move of R shared by one hidden setting
        for x in self.R:
            fb = self.fiber(x)
            if not fb: return False
            _, c = comps(fb, self.h) if self.h else ({}, 1)
            if c != 1: return False
            for i in range(n):
                y = x ^ (1 << i)
                if y in self.R and not any(y in self.levels[g] for g in fb):
                    return False
        return True

    def zero_work(self):
        for g, A in self.levels.items():
            for x in A:
                for i in range(n):
                    y = x ^ (1 << i)
                    if y in self.R and y not in A: return False
        return True

    def counted_least(self):
        for x in self.R:
            dR = dist(self.R, x, n)
            dg = [dist(A, x, n) if x in A else {} for A in self.levels.values()]
            for y, d in dR.items():
                if not any(D.get(y) == d for D in dg):
                    return False
        return True

    def fiber_of_face(self, y, f):
        cs = sub_corners(y, f)
        return [g for g, A in self.levels.items() if all(c in A for c in cs)]

    def strongH(self, maxdim=None):
        """Over every legal face of R (of dimension <= maxdim) the hidden faces that fit form a
        nonempty connected acyclic complex (contractible for h <= 2)."""
        for (y, f) in faces(self.R, n):
            if maxdim is not None and popc(f) > maxdim: continue
            fb = self.fiber_of_face(y, f)
            if not fb: return False
            if self.h:
                b = betti(fb, self.h)
                if b[0] != 1 or any(b[1:]): return False
        return True

    def onto(self):
        return all(self.fiber_of_face(y, f) for (y, f) in faces(self.R, n))

    def bettiEq(self):
        return betti(self.L, self.N) == betti(self.R, n)

    def blind(self):
        """Adaptive play that sees only the reading: every move of R can be made from every hidden
        state with exactly one change of the reading."""
        L = self.L; N = self.N
        pushes = [(i, v) for i in range(N) for v in (0, 1)]
        def push(s, p):
            i, v = p
            t = (s & ~(1 << i)) | (v << i)
            return t if t in L else s
        for x in self.R:
            fx = [x | (g << n) for g in self.fiber(x)]
            for j in range(n):
                y = x ^ (1 << j)
                if y not in self.R: continue
                # least fixed point of winning belief sets
                win = set()
                allsets = [frozenset(c) for k in range(1, len(fx) + 1) for c in itertools.combinations(fx, k)]
                changed = True
                while changed:
                    changed = False
                    for B in allsets:
                        if B in win: continue
                        for p in pushes:
                            ok = True; rest = []
                            for s in B:
                                t = push(s, p)
                                r = t & (NV - 1)
                                if r == x: rest.append(t)
                                elif r != y: ok = False; break
                            if not ok: continue
                            rest = frozenset(rest)
                            if not rest or (rest in win):
                                win.add(B); changed = True; break
                if frozenset(fx) not in win: return False
        return True

def csp2_sets():
    out = []
    for m in range(1 << NV):
        S = [x for x in range(NV) if m >> x & 1]
        if closure(S, 2) == frozenset(S) if S else True:
            out.append(frozenset(S))
    return out

PROPS = ['C', 'counted', 'zero_work', 'onto', 'strongH', 'strongPi', 'bettiEq', 'blind']

def evaluate(M):
    r = {}
    r['C'] = M.C()
    r['counted'] = M.counted_least()
    r['zero_work'] = M.zero_work()
    r['onto'] = M.onto()
    r['strongH'] = M.strongH()
    r['strongPi'] = M.strongH(maxdim=2)
    r['bettiEq'] = M.bettiEq()
    r['blind'] = r['C'] and M.blind()
    return r

COMBOS = [
    ('F',), ('F', 'C'), ('F', 'C', 'blind'), ('F', 'C', 'strongPi'), ('F', 'C', 'strongH'),
    ('F', 'C', 'bettiEq'), ('F', 'C', 'strongH', 'blind'), ('F', 'counted'), ('F', 'C', 'counted'),
    ('F', 'zero_work'),
]


def best_combos(R, cand, h1=True):
    R = frozenset(R)
    best = {cb: False for cb in COMBOS}
    nmach = 0
    facesR = faces(R, n)
    for A0 in cand:
        for A1 in cand:
            if tomask(A0) > tomask(A1): continue
            if A0 | A1 != R: continue
            nmach += 1
            todo = [cb for cb in COMBOS if not best[cb]]
            if not todo: return best, nmach
            M = Machine(R, {0: A0, 1: A1}, 1)
            memo = {'F': True}
            def get(p):
                if p not in memo:
                    if p == 'C': memo[p] = M.C()
                    elif p == 'counted': memo[p] = M.counted_least()
                    elif p == 'zero_work': memo[p] = M.zero_work()
                    elif p == 'onto': memo[p] = all(M.fiber_of_face(y, f) for (y, f) in facesR)
                    elif p == 'strongH': memo[p] = get('onto')  # h=1: fibers nonempty => contractible
                    elif p == 'strongPi': memo[p] = all(M.fiber_of_face(y, f) for (y, f) in facesR if popc(f) <= 2)
                    elif p == 'bettiEq': memo[p] = M.bettiEq()
                    elif p == 'blind': memo[p] = M.blind()
                return memo[p]
            for cb in todo:
                if all(get(p) for p in cb):
                    best[cb] = True
    return best, nmach

if __name__ == "__main__":
    t0 = time.time()
    D2 = csp2_sets()
    print("sets closed under rules on two switches (incl. empty):", len(D2))
    classes = {}
    for m in range(1, 1 << NV):
        S = [x for x in range(NV) if m >> x & 1]
        c = canon(S)
        classes.setdefault(c, S)
    print("classes of nonempty sets:", len(classes), time.time() - t0)
    reps = [S for S in classes.values() if closure(S, 3) != frozenset(S)]
    print("classes not described by rules on three switches:", len(reps))
    summary = {cb: [0, 0] for cb in COMBOS}
    rows = []
    for R in sorted(reps, key=lambda S: (len(S), tomask(S))):
        R = frozenset(R)
        cl3 = closure(R, 3)
        cand = list(set(frozenset(cl3 & D) for D in D2 if (cl3 & D) <= R))
        best, nmach = best_combos(R, cand)
        rows.append((R, nmach, best))
        for cb in COMBOS:
            summary[cb][0 if best[cb] else 1] += 1
        print(len(R), sorted(R), nmach, [ '+'.join(cb) for cb in COMBOS if not best[cb]], round(time.time() - t0), flush=True)
    for cb in COMBOS:
        print(" + ".join(cb), ": one hidden piece enough for", summary[cb][0], "classes, not enough for", summary[cb][1])
    import pickle
    pickle.dump(rows, open('/root/work/compact-limits/h1rows.pkl', 'wb'))
