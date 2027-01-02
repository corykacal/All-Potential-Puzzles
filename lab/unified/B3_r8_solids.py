"""R8 check 7. The repaired shapes as finitely many swept convex polytopes Q'+[0,20B]e over the WHOLE handle region
(spine, active rungs, return rungs, connectors, pads), compared with the intended inequalities, in exact arithmetic.
Membership in the interior: some t in [0,20B] puts p-te strictly inside all faces of Q'."""
import random, sys, time
from fractions import Fraction as F
from B3_r8_core import taus, strands, left_end, right_end
EPS, EG, B, h = F(1, 16), F(1, 32), 1000, F(1, 4)
def inside(p, Q, e):
    lo, hi, lop, hop = F(0), F(20 * B), False, False
    for (a, b, c), k in Q:
        g = a * p[0] + b * p[1] + c * p[2] - k; d = a * e[0] + b * e[1] + c * e[2]
        if d == 0:
            if g >= 0: return False
        else:
            t = F(g) / d
            if d > 0:
                if t >= lo: lo, lop = t, True
            elif t <= hi: hi, hop = t, True
    return lo < hi or (lo == hi and not lop and not hop)
def box(x0, x1, y0, y1): return [((-1, 0, 0), -F(x0)), ((1, 0, 0), F(x1)), ((0, -1, 0), -F(y0)), ((0, 1, 0), F(y1))]
def lines(pts): return [(F(v1 - v0) / (s1 - s0), F(v0) - F(v1 - v0) / (s1 - s0) * s0) for (s0, v0), (s1, v1) in zip([(F(a), F(b)) for a, b in pts], [(F(a), F(b)) for a, b in pts][1:])]
def above(x0, x1, y0, y1, pts, eps=EPS):      # blocks v > max of the lines through pts, + eps
    return (box(x0, x1, y0, y1) + [((m, 0, -1), -(c + eps)) for m, c in lines(pts)] + [((0, 0, 1), F(60))], (0, 0, 1))
def below(x0, x1, y0, y1, pts, eps=EPS):      # mirror image: blocks v < -(max of lines) - eps
    return (box(x0, x1, y0, y1) + [((m, 0, 1), -(c + eps)) for m, c in lines(pts)] + [((0, 0, -1), F(60))], (0, 0, -1))
def ramp(x0, x1, y, full, pts):               # leaning rung wall, half thickness full*tau(s), tau concave through pts
    L = lines(pts); Q = box(x0, x1, y - EG - F(1, 2), y + EG)
    for m, c in L: Q += [((-full * m, 0, -1), full * c), ((-full * m, -1, 1), full * c - y - EG)]
    return (Q, (0, 1, 1))
def val(pts, s):
    P = [(F(a), F(b)) for a, b in pts]
    for (s0, v0), (s1, v1) in zip(P, P[1:]):
        if s0 <= s <= s1: return v0 + (v1 - v0) * (s - s0) / (s1 - s0)
    return None
class Machine:
    def __init__(M, n, r, cmds):
        M.n, M.r, M.cmds = n, r, cmds; M.k = len(cmds); M.T = []; M.info = []
        slots = max(len(strands(n, c['f'])) for c in cmds)
        for c in cmds:
            T_ = taus(n, c); pos = F(12); line = []
            for j, t in enumerate(T_):
                line.append(pos + 1); pos += 2
                if j + 1 < len(T_): pos += T_[j + 1] - t
            E = strands(n, c['f']); E += [('u', i) for i in range(slots - len(E))]
            stop = {e: line[T_.index(F(c['tm'][e[1]]))] if e[0] == 'l' else line[T_.index(F(c['w']) - F(c['tp'][e[1]]))] if e[0] == 'r' else None for e in E}
            M.T.append(pos + 12); M.info.append((E, stop, c['f']))
        M.L = max(M.T) + 2; M.top = F(20 * M.k - 10)
    def random_handle(M, rng):
        """a point of the closed groove region C and where it is"""
        d = lambda: rng.choice((-EG, EG, F(0), F(rng.randint(-8, 8), 8) * EG)); kind = rng.choice('SAAAAAARC'); a = rng.randrange(M.k)
        if kind == 'S': return d(), rng.choice((F(rng.randint(0, int(M.top) * 16), 16), -EG, M.top + EG)), 'hold', a
        if kind == 'C': return M.L + d(), 20 * a + F(rng.randint(0, 160), 16), 'hold', a
        s = F(rng.randint(0, int(M.L * 32)), 32)
        if kind == 'R': return s, 20 * a + 10 + d(), 'hold', a
        return s, 20 * a + d(), 'active', a
    # --- intended blocked sets, straight from the repaired table
    def s_(M, a, x): return min(x, M.T[a] - x) if x <= M.T[a] else F(0)         # distance to the nearer end; 0 on the pad
    def lean(M, y, where, a, x):
        for b in range(2 * M.k):
            if abs(y - 10 * b) <= EG: return 10 * b + EG - y
        return None
    def wall(M, v, x, y, where, a, hold, end):
        """blocked by the walls? hold: wall full up to distance 'hold' from either end, taper 1/2. end: same for spine side"""
        th = []
        if x < F(3, 2) or x > M.L - F(3, 2): th.append((1 - 3 * EPS, 1 - 3 * EPS))
        ya = M.lean(y, where, a, x)
        if ya is not None:
            sp = min(x, M.L - x)
            if where == 'active' or (where == 'hold' and abs(y - 20 * a) <= EG):
                d = M.s_(a, x); tau = min(F(1), max(F(0), 2 * (sp - F(1, 2))), max(F(0), 2 * (hold + F(1, 2) - d)) if M.s_(a, x) > 0 or x <= M.T[a] else F(1))
            else: tau = min(F(1), max(F(0), 2 * (sp - F(1, 2))))
            th.append(((1 - EPS) * tau - ya, (1 - EPS) * tau))
        return any(-m < v < p for p, m in th)
    def solids_X(M, hold=9, s0=F(19, 2)):
        """X against the housing; also D against the plate with hold=2, s0=3"""
        big = (-60, M.L + 60, -60, M.top + 60); out = [above(*big, [(0, 1), (1, 1)]), below(*big, [(0, 1), (1, 1)])]
        for a, T in enumerate(M.T):
            p = [(s0 - h, 1 + h), (s0 + 1, 0), (T - s0 - 1, 0), (T - s0 + h, 1 + h)]
            for g in (above, below): out.append(g(s0 - h, T - s0 + h, 20 * a - 1, 20 * a + 1, p))
            full = 1 - EPS
            out.append(ramp(F(1, 2), hold + F(1, 2), 20 * a, full, [(F(1, 2), 0), (1, 1), (hold, 1), (hold + F(1, 2), 0)]))
            out.append(ramp(T - hold - F(1, 2), M.L - F(1, 2), 20 * a, full, [(T - hold - F(1, 2), 0), (T - hold, 1), (M.L - 1, 1), (M.L - F(1, 2), 0)]))
            out.append(ramp(F(1, 2), M.L - F(1, 2), 20 * a + 10, full, [(F(1, 2), 0), (1, 1), (M.L - 1, 1), (M.L - F(1, 2), 0)]))
        thin = [((0, 0, 1), 1 - 3 * EPS), ((0, 0, -1), 1 - 3 * EPS)]
        out.append((box(-1, F(3, 2), -60, M.top + 60) + thin, (-1, 0, 0))); out.append((box(M.L - F(3, 2), M.L + 1, -60, M.top + 60) + thin, (1, 0, 0)))
        return out
    def want_X(M, v, x, y, where, a, hold=9, s0=F(19, 2)):
        al = F(1)
        if where == 'active' and x <= M.T[a]: al = 1 - min(F(1), max(F(0), M.s_(a, x) - s0))
        return abs(v) > al + EPS or M.wall(v, x, y, where, a, hold, None)
    def solids_Y(M, slot, bar):
        """slider slot (bar=-1 for the barred one) against the plate; the stored scalar is v=-y for both"""
        big = (-60, M.L + 60, -60, M.top + 60); out = [above(*big, [(0, 1), (1, 1)]), below(*big, [(0, 1), (1, 1)])]
        flat = [(0, 0), (1, 0)]
        L = M.L
        for g in (above, below):
            out.append(g(-60, 7 + h, -60, M.top + 60, [(0, 0), (6, 0), (7 + h, 1 + h)]))
            out.append(g(L - F(3, 2), L + 60, -60, M.top + 60, [(L - F(3, 2), 1), (L - 1, 0), (L, 0)]))
            for a, T in enumerate(M.T):
                out.append(g(T - 7 - h, L - F(1, 2), 20 * a - 1, 20 * a + 1, [(T - 7 - h, 1 + h), (T - 6, 0), (L - 1, 0), (L - F(1, 2), 1)]))
                out.append(g(F(1, 2), L - F(1, 2), 20 * a + 9, 20 * a + 11, [(F(1, 2), 1), (1, 0), (L - 1, 0), (L - F(1, 2), 1)]))
        for a, T in enumerate(M.T):
            E, stop, f = M.info[a]; e = E[slot]; full = 1 - EPS
            out.append(ramp(F(15, 2), T - F(15, 2), 20 * a, full, [(F(15, 2), 0), (8, 1), (T - 8, 1), (T - F(15, 2), 0)]))
            # upper bound on y means v=-y is blocked below; for the barred slider it is the other side
            g = below if bar > 0 else above; yy = (20 * a - 1, 20 * a + 1); z = lambda p: [(s, v) for s, v in p]
            le = e[0] != 'u' and left_end(e) is not None; ri = e[0] != 'u' and right_end(e, f) is not None
            if not le:
                out.append(g(6 - h, 9 + h, *yy, z([(6 - h, h), (7, -1), (8, -1), (9 + h, h)])))
            if not ri:
                out.append(g(T - 9 - h, T - 6 + h, *yy, z([(T - 9 - h, h), (T - 8, -1), (T - 7, -1), (T - 6 + h, h)])))
            if e[0] == 'l': out.append(g(stop[e], T - 11, *yy, flat))
            if e[0] == 'r': out.append(g(11, stop[e], *yy, flat))
        return out
    def want_Y(M, v, x, y, where, a, slot, bar):
        if where != 'active' or x > M.T[a]: return abs(v) > EPS
        T = M.T[a]; s = M.s_(a, x); al = min(F(1), max(F(0), s - 6)); E, stop, f = M.info[a]; e = E[slot]
        if abs(v) > al + EPS: return True
        if F(15, 2) < s:
            tau = min(F(1), 2 * (s - F(15, 2))); lean = 20 * a + EG - y
            if -(1 - EPS) * tau < v < (1 - EPS) * tau - lean: return True
        y_up = -v if bar > 0 else v                     # the coordinate that the one-sided drive bounds from above
        end = e[0] != 'u' and (left_end(e) if x < T / 2 else right_end(e, f)) is not None
        if not end and 6 - h < s < 9 + h and y_up > val([(6 - h, h), (7, -1), (8, -1), (9 + h, h)], s) + EPS: return True
        if e[0] == 'l' and stop[e] < x < T - 11 and y_up > EPS: return True
        if e[0] == 'r' and 11 < x < stop[e] and y_up > EPS: return True
        return False
    OM = [(5, 3), (F(11, 2), 1), (6, 1), (7, 0), (F(19, 2), 0), (F(21, 2), 1), (11, 1), (F(23, 2), 3)]
    KA = [(F(1, 2), 3), (1, 0), (3, 0), (4, 1), (5, 1), (F(11, 2), 3)]
    def solids_tie(M, a, mirror, kind):
        """X-Y tie (two-sided) or X-D tie (one-sided, kind 'd+' : x-d<=ka, 'd-' : x-d>=-ka) on rung a"""
        T = M.T[a]; yy = (20 * a - 1, 20 * a + 1); out = []
        runs = [[(5, 3), (F(11, 2), 1), (6 + h, 1)], [(6 - h, 1 + h), (7, 0), (F(19, 2), 0), (F(21, 2) + h, 1 + h)], [(F(21, 2) - h, 1), (11, 1), (F(23, 2), 3)]] if kind == 'y' else \
               [[(F(1, 2), 3), (1, 0), (3, 0), (4 + h, 1 + h)], [(4 - h, 1), (5, 1), (F(11, 2), 3)]]
        for p in runs:
            q = [(T - s, v) for s, v in reversed(p)] if mirror else p
            for g in ((above, below) if kind == 'y' else (above,) if kind == 'd+' else (below,)): out.append(g(q[0][0], q[-1][0], *yy, q))
        return out
    def want_tie(M, v, x, where, a, mirror, kind):
        if where != 'active' or x > M.T[a]: return False
        s = M.T[a] - x if mirror else x; b = val(M.OM if kind == 'y' else M.KA, s)
        if b is None or s in ((5, F(23, 2)) if kind == 'y' else (F(1, 2), F(11, 2))): return False
        return (abs(v) > b + EPS) if kind == 'y' else (v > b + EPS) if kind == 'd+' else (v < -b - EPS)
def region(M):
    """closed rectangles whose union is the groove region C, tagged"""
    R = [((-EG, EG), (-EG, M.top + EG), 'hold', 0)]
    for a in range(M.k): R += [((-EG, M.L + EG), (20 * a - EG, 20 * a + EG), 'active', a), ((-EG, M.L + EG), (20 * a + 10 - EG, 20 * a + 10 + EG), 'hold', a), ((M.L - EG, M.L + EG), (20 * a - EG, 20 * a + 10 + EG), 'hold', a)]
    return R
def faces(M, fam):
    """Every vertical face (constant x or constant y) of a bound, tie or drive solid that the handle can reach: the floor of
    that solid there must lie strictly above every value of the scalar that legal poses take there. The value in use is taken
    from the table: the largest w (or -w) not blocked at that handle position, scanned at pitch eps/2 and shifted by 1/1000."""
    met = clear = 0; genuine = []
    for name, S, want in fam:
        for Q, e in S:
            if e not in ((0, 0, 1), (0, 0, -1)): continue
            (x0, x1, y0, y1) = (-Q[0][1], Q[1][1], -Q[2][1], Q[3][1]); up = e[2]; low = [q for q in Q[4:] if q[0][2] * up < 0]
            floor = lambda x: max(-(k - n[0] * x) for n, k in low)           # blocked: up*w > floor(x)
            for (X, Y, w, a) in region(M):
                pts = [(x, y) for x in (x0, x1) if X[0] <= x <= X[1] for y in (Y[0], (Y[0] + Y[1]) / 2, Y[1]) if y0 <= y <= y1]
                if max(X[0], x0) <= min(X[1], x1): pts += [(x, y) for y in (y0, y1) if Y[0] <= y <= Y[1] for x in (max(X[0], x0), min(X[1], x1))]
                for x, y in pts:
                    # label-free worst case: any value the table leaves legal at (x,y) on this side
                    top = max(up * v for v in (F(j, 32) + d for j in range(-72, 73) for d in (0, F(1, 1000), -F(1, 1000))) if not want(v, x, y, w, a))
                    met += 1
                    if floor(x) > top: clear += 1
                    else: genuine.append((name, 'x=%s' % x, 'y=%s' % y, 'floor %s' % float(floor(x)), 'largest legal %s' % float(top)))
    print('vertical faces within reach of the handle:', met, '; floor above everything legal at', clear); print('   the others (stop cliffs, sliders walled to the far side there):', sorted({g[0] + ' ' + g[1] for g in genuine}))
if __name__ == '__main__':
    t0 = time.time(); rng = random.Random(12); N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    cmds = [dict(f={0: 1}, w=F(1), tm={1: F(1, 2)}, tp={0: F(1, 4)}), dict(f={0: 1, 1: 0}, w=F(1, 2), tm={}, tp={})]
    M = Machine(2, [0, 1], cmds); fam = [('X', M.solids_X(), lambda v, x, y, w, a: M.want_X(v, x, y, w, a)),
        ('D', M.solids_X(2, F(3)), lambda v, x, y, w, a: M.want_X(v, x, y, w, a, 2, F(3)))]
    for sl in range(3):
        for bar in (1, -1): fam.append((f'Y slot {sl} rail {bar}', M.solids_Y(sl, bar), lambda v, x, y, w, a, sl=sl, bar=bar: M.want_Y(v, x, y, w, a, sl, bar)))
    for a in (0, 1):
        for mir in (False, True):
            for kind in ('y', 'd+', 'd-'): fam.append((f'tie rung {a} {"right" if mir else "left"} {kind}', M.solids_tie(a, mir, kind), lambda v, x, y, w, a2, a=a, mir=mir, kind=kind: M.want_tie(v, x, w, a, mir, kind) if a2 == a else False))
    tot = blk = 0
    for name, S, want in fam:
        for _ in range(N):
            x, y, w, a = M.random_handle(rng)
            lev = rng.choice((0, 1, 0, rng.randint(-32, 32) * F(1, 16), max(F(0), min(F(1), M.s_(a, x) - 6)), 1 - max(F(0), min(F(1), M.s_(a, x) - F(19, 2))), 1 - max(F(0), min(F(1), M.s_(a, x) - 3))))
            v = rng.choice((1, -1)) * (lev + rng.choice((-1, 1, 0)) * EPS + rng.choice((0, F(1, 1000), -F(1, 1000), -EG, EG, F(1, 7))))
            got = any(inside((x, y, v), Q, e) for Q, e in S); exp = want(v, x, y, w, a); tot += 1; blk += got
            assert got == exp, (name, 'x', float(x), 'y', float(y), 'v', float(v), w, a, 'solid', got, 'table', exp)
        print('ok', name, len(S), 'solid pairs', flush=True)
    faces(M, fam)
    print(tot, 'displacements,', blk, 'blocked: solids and table agree exactly on the whole handle region', round(time.time() - t0, 1), 's')
