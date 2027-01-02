"""Referee R8. Independent model of NOTE.md (task B3). Nothing is imported from the author's scripts.

Three layers.
 1. minimax(): least guaranteed cost of a finite game against nature, by Knuth's generalisation of Dijkstra.
 2. pstar(), bounce(): P* written from the text of section 1, and the "bounce only" contract of section 5.
 3. Rung: the inequality model of one active rung in exact integer arithmetic. No label is assumed: the hidden state is
    the sign pattern of whatever sliders are walled at that place, every sign pattern is tried, and connectivity is derived.
    style='drawn'    : section 3 of the note.
    style='repaired' : tapered walls, funnels on ties, half-way stop cliffs, no seams (REVIEW_R8.md, repair R2).
    phys() plays the game with the handle on a fine grid and the hidden state = set of possible sign patterns."""
from fractions import Fraction as F
from functools import lru_cache
import heapq, itertools

INF = float('inf')

# ---------------------------------------------------------------- layer 1
def minimax(start, moves, win):
    idx = {start: 0}; todo = [start]; nmov = []; mov_owner = []; mov_left = []; mov_val = []; rev = [[]]; names = [start]
    wins = []
    while todo:
        s = todo.pop(); i = idx[s]
        if win(s): wins.append(i); continue
        for outcomes in moves(s):
            m = len(mov_owner); mov_owner.append(i); mov_left.append(len(outcomes)); mov_val.append(0)
            for c, t in outcomes:
                j = idx.get(t)
                if j is None:
                    j = idx[t] = len(rev); rev.append([]); names.append(t); todo.append(t)
                rev[j].append((m, c))
    V = [INF] * len(rev); done = [False] * len(rev); heap = [(0, i) for i in wins]
    for i in wins: V[i] = 0
    heapq.heapify(heap)
    while heap:
        v, i = heapq.heappop(heap)
        if done[i] or v > V[i]: continue
        done[i] = True
        for m, c in rev[i]:
            mov_left[m] -= 1
            if v + c > mov_val[m]: mov_val[m] = v + c
            if mov_left[m] == 0:
                o = mov_owner[m]
                if not done[o] and mov_val[m] < V[o]:
                    V[o] = mov_val[m]; heapq.heappush(heap, (V[o], o))
    return V[0]

def classes(items, key):
    d = {}
    for x in items: d.setdefault(key(x), set()).add(x)
    return [frozenset(v) for v in d.values()]

# ---------------------------------------------------------------- layer 2
def strands(n, f):
    im = set(f.values())
    return [('t', q) for q in range(n) if q in f] + [('l', q) for q in range(n) if q not in f] + [('r', q) for q in range(n) if q not in im]
def left_end(e): return None if e[0] == 'r' else e[1]
def right_end(e, f): return f[e[1]] if e[0] == 't' else (e[1] if e[0] == 'r' else None)

def taus(n, c):
    return sorted({F(0), F(c['w'])} | {F(c['tm'][q]) for q in range(n) if q not in c['f']} |
                  {F(c['w']) - F(c['tp'][q]) for q in range(n) if q not in c['f'].values()})

def pstar(n, r, cmds, I, G):
    data = []
    for c in cmds:
        T = taus(n, c); E = strands(n, c['f'])
        data.append((T, {left_end(e): e for e in E if left_end(e) is not None},
                     {right_end(e, c['f']): e for e in E if right_end(e, c['f']) is not None},
                     {e: (T.index(F(c['tm'][e[1]])) if e[0] == 'l' else T.index(F(c['w']) - F(c['tp'][e[1]])) if e[0] == 'r' else None) for e in E}))
    def hub(Q): return [(0, ('hub', B)) for B in classes(Q, lambda q: r[q])]
    def moves(s):
        if s[0] == 'hub':
            out = []
            for a, (T, L, R, _) in enumerate(data):
                out.append([(0, ((a, 0, 0), frozenset(L[q] for q in s[1])))])
                out.append([(0, ((a, len(T) - 1, 1), frozenset(R[q] for q in s[1])))])
            return out
        (a, j, side), B = s; T, L, R, stop = data[a]; f = cmds[a]['f']; out = []
        bad = frozenset(e for e in B if stop[e] == j and e[0] == ('l' if side == 0 else 'r'))
        out.append(([(0, ((a, j, side), bad))] if bad else []) + ([(0, ((a, j, 1 - side), B - bad))] if B - bad else []))
        if side == 0:
            out.append([(T[j] - T[j - 1], ((a, j - 1, 1), B))] if j > 0 else hub({left_end(e) for e in B}))
        else:
            out.append([(T[j + 1] - T[j], ((a, j + 1, 0), B))] if j + 1 < len(T) else hub({right_end(e, f) for e in B}))
        return out
    win = lambda s: s[0] == 'hub' and s[1] <= G
    return max(minimax(('hub', B), moves, win) for B in classes(I, lambda q: r[q]))

def bounce(n, r, cmds, I, G, beta):
    """section 5 contract: success costs w, blocked attempt costs beta[(a,sign)], is reported, leaves q fixed; nothing else."""
    L = []
    for a, c in enumerate(cmds):
        L.append((c['f'], F(c['w']), beta[a, 1])); L.append(({v: k for k, v in c['f'].items()}, F(c['w']), beta[a, -1]))
    def moves(B):
        for f, w, b in L:
            out = [(w, X) for X in classes({f[q] for q in B if q in f}, lambda q: r[q])]
            no = frozenset(q for q in B if q not in f)
            yield out + ([(b, no)] if no else [])
    return max(minimax(B, moves, lambda s: s <= G) for B in classes(I, lambda q: r[q]))

def menu_value(n, r, cmds, I, G):
    """Corollary 2(a): r(q) together with the full signed menu; only commands allowed throughout the belief are issued."""
    L = []
    for c in cmds: L.append((c['f'], F(c['w']))); L.append(({v: k for k, v in c['f'].items()}, F(c['w'])))
    key = lambda q: (r[q], tuple(q in f for f, _ in L))
    def moves(B):
        for f, w in L:
            if all(q in f for q in B): yield [(w, X) for X in classes({f[q] for q in B}, key)]
    return max(minimax(B, moves, lambda s: s <= G) for B in classes(I, key))

# ---------------------------------------------------------------- layer 3
U = 1 << 9        # integer unit: 1 = 512; eps=1/16 -> 32; eg=1/32 -> 16; eta=1/128 -> 4
EPS, EG, ETA = U // 16, U // 32, U // 128
def I_(x):
    y = F(x) * U; assert y.denominator == 1, x
    return int(y)

class Rung:
    """Constraints val[u]-val[v] <= b(s)+slack, b piecewise linear in s; 'ground' is the constant 0.
    Each constraint is a list of linear pieces (s0,s1,b0,b1). Walls: two one-sided constraints, chosen by the sign."""
    def __init__(R, n, r, c, slots, style='drawn', slack=None, rho=2 * EG):
        R.n, R.r, R.c, R.style = n, r, c, style
        R.slack = EPS if slack is None else slack
        R.rho = rho                       # transverse position: distance from the upper groove edge, 0..2*EG
        f = c['f']; R.f = f; R.T_ = taus(n, c); R.O = sorted(set(r))
        R.E = strands(n, f) + [('u', i) for i in range(slots - len(strands(n, f)))]; assert len(R.E) == slots
        pos = F(12); R.line = []; R.corr = []
        for j, t in enumerate(R.T_):
            R.line.append(pos + 1); pos += 2
            if j + 1 < len(R.T_): R.corr.append((pos, pos + R.T_[j + 1] - t)); pos += R.T_[j + 1] - t
        R.T = pos + 12
        R.stop = {e: (R.line[R.T_.index(F(c['tm'][e[1]]))] if e[0] == 'l' else
                      R.line[R.T_.index(F(c['w']) - F(c['tp'][e[1]]))] if e[0] == 'r' else None) for e in R.E}
        R.var = [('x', i) for i in range(n)] + [('X', i) for i in range(n)] + [('y', e) for e in R.E] + [('Y', e) for e in R.E] + [('d', o) for o in R.O]
        R.ix = {v: k + 1 for k, v in enumerate(R.var)}; R.N = len(R.var) + 1     # 0 = ground
        R.con = []; R.wall = []
        (R.drawn if style == 'drawn' else R.repaired)()
        bp = {F(0), R.T} | set(R.line) | {x for g in R.corr for x in g}
        for _, _, P, _ in R.con:
            for s0, s1, _, _ in P: bp |= {s0, s1}
        for _, P, *_ in R.wall:
            for s0, s1, _, _ in P: bp |= {s0, s1}
        R.bp = sorted(bp); R.m = len(R.bp) - 1
        R.cells = {}
    # --- helpers for piecewise linear functions of s given by corner points
    def pl(R, pts): return [(F(a), F(b), F(u), F(v)) for (a, u), (b, v) in zip(pts, pts[1:]) if a != b]
    def mir(R, pts): return [(R.T - s, v) for s, v in reversed(pts)]
    def add(R, u, v, pts, name):       # val[u]-val[v] <= pts + slack
        R.con.append((R.ix.get(u, 0), R.ix.get(v, 0), R.pl(pts), name))
    def addwall(R, v, pts, name, lean, scale): R.wall.append((R.ix[v], R.pl(pts), name, lean, scale))
    def upper(R, v, pts, name): R.add(v, None, pts, name)
    def lower(R, v, pts, name): R.add(None, v, [(s, -b) for s, b in pts], name)
    def sym(R, v, pts, name): R.upper(v, pts, name); R.lower(v, [(s, -b) for s, b in pts], name)
    # --- the note, section 3
    def drawn(R):
        T = R.T; n = R.n
        for v in R.var:
            if v[0] in 'xX': R.sym(v, [(0, 1), (F(19, 2), 1), (F(21, 2), 0), (T - F(21, 2), 0), (T - F(19, 2), 1), (T, 1)], 'bound ' + v[0])
            if v[0] in 'yY': R.sym(v, [(0, 0), (6, 0), (7, 1), (T - 7, 1), (T - 6, 0), (T, 0)], 'bound ' + v[0])
            if v[0] == 'd': R.sym(v, [(0, 1), (3, 1), (4, 0), (T - 4, 0), (T - 3, 1), (T, 1)], 'bound d')
            full = 1 - F(1, 16)
            if v[0] in 'xXd':                       # spine / connector wall over the first unit, rung wall from 1/2 on
                end = 2 if v[0] == 'd' else 9
                for g in (lambda p: p, R.mir):
                    R.addwall(v, g([(0, 1), (1, 1)]), 'spine wall ' + v[0], False, full)
                    R.addwall(v, g([(F(1, 2), 1), (end, 1)]), 'wall ' + v[0], True, full)
            else: R.addwall(v, [(8, 1), (T - 8, 1)], 'wall ' + v[0], True, full)
        om = [(F(11, 2), 1), (6, 1), (7, 0), (F(19, 2), 0), (F(21, 2), 1), (11, 1)]
        ka = [(1, 0), (3, 0), (4, 1), (5, 1)]
        for side in (0, 1):
            g = (lambda p: p) if side == 0 else R.mir
            for e in R.E:
                i = (left_end(e) if side == 0 else right_end(e, R.f)) if e[0] != 'u' else None
                if i is not None:
                    for a, b in ((('x', i), ('y', e)), (('X', i), ('Y', e))):
                        R.add(a, b, g(om), 'tie xy'); R.add(b, a, g(om), 'tie xy')
                else:
                    dr = [(0, 0), (6, 0), (7, -1), (12, -1)]
                    R.upper(('y', e), g(dr), 'drive'); R.lower(('Y', e), [(s, -b) for s, b in g(dr)], 'drive')
            for i in range(n):
                for o in R.O:
                    if R.r[i] == o: R.add(('x', i), ('d', o), g(ka), 'tie xd')
                    else: R.add(('d', o), ('X', i), g(ka), 'tie xd')
        for e in R.E:
            if e[0] == 'l': seg = [(R.stop[e], -1), (T - 12, -1)]
            elif e[0] == 'r': seg = [(12, -1), (R.stop[e], -1)]
            else: continue
            R.upper(('y', e), seg, 'stop ' + str(e)); R.lower(('Y', e), [(s, -b) for s, b in seg], 'stop ' + str(e))
    # --- REVIEW_R8.md, repair R2
    def repaired(R):
        T = R.T; n = R.n
        for v in R.var:
            if v[0] in 'xX': R.sym(v, [(0, 1), (F(19, 2), 1), (F(21, 2), 0), (T - F(21, 2), 0), (T - F(19, 2), 1), (T, 1)], 'bound ' + v[0])
            if v[0] in 'yY': R.sym(v, [(0, 0), (6, 0), (7, 1), (T - 7, 1), (T - 6, 0), (T, 0)], 'bound ' + v[0])
            if v[0] == 'd': R.sym(v, [(0, 1), (3, 1), (4, 0), (T - 4, 0), (T - 3, 1), (T, 1)], 'bound d')
            full = 1 - F(1, 16); thin = 1 - F(3, 16)
            if v[0] in 'xXd':                       # thinner spine wall over 3/2 units, tapered rung wall
                end = 2 if v[0] == 'd' else 9
                for g in (lambda p: p, R.mir):
                    R.addwall(v, g([(0, 1), (F(3, 2), 1)]), 'spine wall ' + v[0], False, thin)
                    R.addwall(v, g([(F(1, 2), 0), (1, 1), (end, 1), (end + F(1, 2), 0)]), 'wall ' + v[0], True, full)
            else: R.addwall(v, [(F(15, 2), 0), (8, 1), (T - 8, 1), (T - F(15, 2), 0)], 'wall ' + v[0], True, full)
        om = [(5, 3), (F(11, 2), 1), (6, 1), (7, 0), (F(19, 2), 0), (F(21, 2), 1), (11, 1), (F(23, 2), 3)]
        ka = [(F(1, 2), 3), (1, 0), (3, 0), (4, 1), (5, 1), (F(11, 2), 3)]
        for side in (0, 1):
            g = (lambda p: p) if side == 0 else R.mir
            for e in R.E:
                i = (left_end(e) if side == 0 else right_end(e, R.f)) if e[0] != 'u' else None
                if i is not None:
                    for a, b in ((('x', i), ('y', e)), (('X', i), ('Y', e))):
                        R.add(a, b, g(om), 'tie xy'); R.add(b, a, g(om), 'tie xy')
                else:
                    dr = [(F(23, 4), F(1, 4)), (7, -1), (8, -1), (F(37, 4), F(1, 4))]
                    R.upper(('y', e), g(dr), 'drive'); R.lower(('Y', e), [(s, -b) for s, b in g(dr)], 'drive')
            for i in range(n):
                for o in R.O:
                    if R.r[i] == o: R.add(('x', i), ('d', o), g(ka), 'tie xd')
                    else: R.add(('d', o), ('X', i), g(ka), 'tie xd')
        for e in R.E:
            if e[0] == 'l': seg = [(R.stop[e], 0), (T - 11, 0)]
            elif e[0] == 'r': seg = [(11, 0), (R.stop[e], 0)]
            else: continue
            R.upper(('y', e), seg, 'stop ' + str(e)); R.lower(('Y', e), [(s, -b) for s, b in seg], 'stop ' + str(e))
    # --- systems of difference constraints
    def at(R, P, k, s):
        """value at s of the piecewise linear list P on elementary interval k, or None if absent there"""
        mid = (R.bp[k] + R.bp[k + 1]) / 2
        for s0, s1, b0, b1 in P:
            if s0 <= mid <= s1: return b0 + (b1 - b0) * (s - s0) / (s1 - s0)
        return None
    def walled(R, k): return sorted({v for v, P, *_ in R.wall if R.at(P, k, R.bp[k]) is not None})
    def wallside(R, v, thick, sign, lean, scale):
        """constraint (u,v,b) for a slider on the given side of a wall of relative thickness 0..1.
        X walls lean on their + side, Y and D walls on their - side, because the note uses v=-y and v=-d there."""
        full = I_(thick * scale)
        lean = R.rho if lean else 0
        isx = v <= 2 * R.n
        if sign > 0: return (0, v, -(full - (lean if isx else 0)))
        return (v, 0, -(full - (0 if isx else lean)))
    @lru_cache(maxsize=None)
    def base(R, k, s):
        best = {}
        for u, v, P, name in R.con:
            b = R.at(P, k, s)
            if b is not None:
                b = I_(b) + R.slack
                if (u, v) not in best or b < best[u, v][0]: best[u, v] = (b, name)
        W = [(v, R.at(P, k, s), lean, scale, name) for v, P, name, lean, scale in R.wall if R.at(P, k, s) is not None]
        return [(u, v, b, name) for (u, v), (b, name) in best.items()], W
    def system(R, k, s, sg):
        """all constraints in force just inside elementary interval k, evaluated at s; sg: dict var->sign for walled sliders"""
        C, W = R.base(k, s)
        return C + [R.wallside(v, th, sg[v], lean, scale) + (name,) for v, th, lean, scale, name in W if v in sg]
    def closure(R, S):
        """shortest paths: D[v][u] = max of val[u]-val[v]. None if infeasible."""
        N = R.N; D = [[INF] * N for _ in range(N)]
        for i in range(N): D[i][i] = 0
        for u, v, b, *_ in S:
            if b < D[v][u]: D[v][u] = b
        for k in range(N):
            Dk = D[k]
            for i in range(N):
                a = D[i][k]
                if a == INF: continue
                Di = D[i]
                for j in range(N):
                    t = a + Dk[j]
                    if t < Di[j]: Di[j] = t
        return None if any(D[i][i] < 0 for i in range(N)) else D
    def feasible(R, S):
        N = R.N; d = [0] * N
        for it in range(N + 1):
            ch = False
            for u, v, b, *_ in S:
                if d[v] + b < d[u]: d[u] = d[v] + b; ch = True
            if not ch: return True
        return False
    def patterns(R, k, s, fixed):
        """all sign patterns of the sliders walled on interval k that are feasible at s and agree with 'fixed'"""
        W = R.walled(k); base = {v: fixed[v] for v in W if v in fixed}
        if not R.feasible(R.system(k, s, base)): return []
        res = [base]
        for v in W:
            if v in base: continue
            res = [{**p, v: t} for p in res for t in (1, -1) if R.feasible(R.system(k, s, {**p, v: t}))]
        return [tuple(sorted(p.items())) for p in res]
    @lru_cache(maxsize=None)
    def neighbours(R, k, sg, step):
        """patterns on interval k+step that some legal joint motion reaches from pattern sg on interval k (handle passes the
        common end). Both slices lie in the fibre over the common end with the commonly walled signs fixed; that fibre is an
        intersection of half-spaces, hence convex, so 'both slices nonempty and common signs equal' is exactly reachability."""
        j = k + step
        if not 0 <= j < R.m: return ()
        s = R.bp[k + 1] if step > 0 else R.bp[k]
        if not R.feasible(R.system(k, s, dict(sg))): return ()
        common = set(R.walled(j)); fixed = {v: t for v, t in sg if v in common}
        return tuple(R.patterns(j, s, fixed))
    def far_ok(R, k, sg):
        """the convex cell is nonempty over the whole elementary interval"""
        return all(R.feasible(R.system(k, s, dict(sg))) for s in (R.bp[k], R.bp[k + 1]))
    def seat(R, q):
        p = {}
        for i in range(R.n): p[R.ix['x', i]] = 1 if i == q else -1; p[R.ix['X', i]] = -1 if i == q else 1
        for o in R.O: p[R.ix['d', o]] = 1 if R.r[q] == o else -1
        return tuple(sorted(p.items()))
    def label(R, sg):
        """state read from X signs of a pattern at either end; None if it is not one of the n legal ones"""
        for q in range(R.n):
            if sg == R.seat(q): return q
        return None
    def explore(R, q, side):
        """every (interval, pattern) reachable from the seat label q at the left (0) or right (1) end"""
        k = 0 if side == 0 else R.m - 1; start = (k, R.seat(q)); assert R.far_ok(*start)
        seen = {start}; todo = [start]; stops = set()
        while todo:
            k, sg = todo.pop()
            for step in (1, -1):
                nb = R.neighbours(k, sg, step)
                if not nb and 0 <= k + step < R.m: stops.add((R.bp[k + 1] if step > 0 else R.bp[k], step))
                for p in nb:
                    assert R.far_ok(k + step, p), 'cell closes inside an interval'
                    if (k + step, p) not in seen: seen.add((k + step, p)); todo.append((k + step, p))
        return seen, stops

    @lru_cache(maxsize=None)
    def blunt(R, k, sg, step):
        """Faces met end-on. Handle at the common end of intervals k and k+step, coming from pattern sg on k. List every
        constraint of the next interval that SOME hidden position of the present fibre violates: there the handle push meets a
        face whose normal has no component on any hidden slider. Empty list = no such face within reach."""
        j = k + step; s = R.bp[k + 1] if step > 0 else R.bp[k]; out = []
        D = R.closure(R.system(k, s, dict(sg)))
        nb = R.neighbours(k, sg, step)
        if not nb: return [('GENUINE STOP', 0)]
        for p in nb:
            for u, v, b, name in R.system(j, s, dict(p)):
                if D[v][u] > b: out.append((name, None if D[v][u] == INF else (D[v][u] - b) / EPS))
        return sorted(set(out), key=str)
    @lru_cache(maxsize=None)
    def dsigns(R, k, s, sg):
        """for each display slider: +1/-1 if its sign is forced over the whole fibre at s, else 0"""
        D = R.closure(R.system(k, s, dict(sg))); o = []
        for w in R.O:
            i = R.ix['d', w]; hi, lo = D[0][i], -D[i][0]
            o.append(1 if lo > 0 else -1 if hi < 0 else 0)
        return tuple(o)

def phys(n, r, rungs, eyes, I, G, h=F(1, 4), nature='NJ'):
    """Guaranteed cost with the handle on a grid of pitch h, sitting at odd multiples of h/2 on each active rung, plus one place
    for the region where nothing changes (spine, return rungs, connectors, pads).
    Hidden state: the set of sign patterns still possible. Seen after every grid step: moved or not, and the forced display
    signs computed with the rungs in 'eyes' (slack 0 = canonical nature, slack 2 eps = worst case)."""
    G = frozenset(G); memo = {}
    def spot(R, g):
        s = h * (2 * g + 1) / 2
        k = memo.get((id(R), g))
        if k is None:
            k = next(k for k in range(R.m) if R.bp[k] < s < R.bp[k + 1]); memo[id(R), g] = k
        return k, s
    def xd(R, sg): return tuple((v, t) for v, t in sg if v <= 2 * n or R.var[v - 1][0] == 'd')
    def see(a, g, sg):
        k, s = spot(rungs[a], g); return eyes[a].dsigns(k, s, sg)
    hubkey = lambda q: rungs[0].seat(q)          # X and D signs; the same numbering of X in all rungs
    def tohub(a, B):
        R = rungs[a]; Q = [R.label(xd(R, sg)) for sg in B]; assert None not in Q
        return [(0, ('hub', X)) for X in classes(Q, lambda q: r[q])]
    def moves(st):
        if st[0] == 'hub':
            for a, R in enumerate(rungs):
                for g in (0, int(R.T / h) - 1):
                    yield [(0, ((a, g), frozenset(R.seat(q) for q in st[1])))]
            return
        (a, g), B = st; R = rungs[a]; last = int(R.T / h) - 1
        for step in (1, -1):
            if (g == 0 and step < 0) or (g == last and step > 0): yield tohub(a, B); continue
            k, s = spot(R, g); k2, s2 = spot(R, g + step)
            lo, hi = min(s, s2), max(s, s2); cost = sum((max(F(0), min(hi, B1) - max(lo, A1)) for A1, B1 in R.corr), F(0))
            moved = set(); held = set()
            for sg in B:
                if k2 == k: moved.add(sg); continue
                nb = R.neighbours(k, sg, step)
                moved |= set(nb)
                if not nb or (nature == 'FR' and R.blunt(k, sg, step)): held.add(sg)
            out = [(cost, ((a, g + step), X)) for X in classes(moved, lambda sg: see(a, g + step, sg))]
            if held:
                node = R.bp[k + 1] if step > 0 else R.bp[k]
                assert not any(A1 < node < B1 for A1, B1 in R.corr)
                out.append((0, ((a, g), frozenset(held))))
            yield out
    win = lambda st: st[0] == 'hub' and st[1] <= G
    return max(minimax(('hub', B), moves, win) for B in classes(I, lambda q: r[q]))
