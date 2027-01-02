"""Checks behind REVIEW_R7.md (referee of E1 and E2). Single process, about two minutes.
    python3 -B E1_review_R7_checks.py
Written independently of E2/check.py. Floating point unless stated. These are tests, not proofs.
  1  loose_path ring argument: which rotations fit the zero-trim trays
  2  loose_path bank for the smallest command graph (2 seats, 1 transition, 4 segments): coverage, f = distance
  3  two banks with real offsets and rotated rods: every yawed pose tried has an interior overlap
  4  E1 step 1: a level of the trimmed bank with an extra component, at the same scaled height for three trims
  5  E2 theorem 1, exact rationals: the special rod, also against the acceptance test in lab/lane_plate.py
  6  E2 theorem 4b: sampled combing paths
  7  E2 theorem 5: range of the overlap g
  8  nominal prices: exact safe sets for the puck
  9  the whole two-body device for that smallest graph, all rods, attachments, backings, posts, bridges, rings and shell
     blocks at zero trim: registered poses have no interior overlap, and leaving the allowed box hits the shell
"""
import sys, math, itertools, random, time
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull, HalfspaceIntersection
from scipy.ndimage import label
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..'))
from lane_plate import compile_tracks, inside, sub, cross, dot
T0 = time.time()
def say(*a): print("[%3ds]" % (time.time()-T0), *a, flush=True)

# ------------------------------------------------------------------ 1 rings
def rings():
    rng = np.random.default_rng(1); R = 1000.
    def dev(w):
        th = np.linalg.norm(w, axis=1); k = w/np.maximum(th, 1e-300)[:, None]
        K = np.zeros((len(w), 3, 3))
        K[:, 0, 1] = -k[:, 2]; K[:, 0, 2] = k[:, 1]; K[:, 1, 0] = k[:, 2]
        K[:, 1, 2] = -k[:, 0]; K[:, 2, 0] = -k[:, 1]; K[:, 2, 1] = k[:, 0]
        return np.sin(th)[:, None, None]*K+(2*np.sin(th/2)**2)[:, None, None]*(K@K)
    for tau in (1e-4, 1e-5, 1e-6):
        bar = tilt = yaw = 0
        for scale in 10.**np.arange(-9, -.8, .25):
            w = rng.normal(size=(40000, 3)); w *= scale/np.linalg.norm(w, axis=1)[:, None]
            w[:15000, :2] *= 10**rng.uniform(-6, 0, (15000, 1)); w[15000:30000, 2] *= 10**rng.uniform(-6, 0, 15000)
            D = dev(w); U = D+np.eye(3); ok = abs(D).sum(2).max(1) <= 1/8
            e1 = R*(D[:, 0, 0]+abs(U[:, 0, 1]))+abs(U[:, 0, 2]); e2 = R*(D[:, 1, 1]+abs(U[:, 1, 0]))+abs(U[:, 1, 2])
            e3 = R*(abs(U[:, 2, 0])+abs(U[:, 2, 1]))+U[:, 2, 2]
            b = ok & (e1 <= tau) & (e2 <= tau) & (e3 <= 1.5+tau); p = ok & (e1 <= .5+tau) & (e2 <= .5+tau) & (e3 <= 1+tau)
            if b.any(): bar = max(bar, np.linalg.norm(w[b], axis=1).max())
            if p.any(): tilt = max(tilt, np.linalg.norm(w[p][:, :2], axis=1).max()); yaw = max(yaw, abs(w[p][:, 2]).max())
        say("1 walls relaxed by %.0e: R*(bar rotation) <= %.4f, R*(plate tilt) <= %.5f, R*(plate yaw) <= %.3f" % (tau, bar*R, tilt*R, yaw*R))

# ------------------------------------------------------------------ 2 bank
V = np.array([[.15, .25, 0], [.42, .78, .5], [.50, .47, 1.], [.58, .16, .5], [.87, .36, 0]])
SEG = [(V[i], V[i+1]) for i in range(4)]
def normals(s):
    d = s[1]-s[0]; out = []
    for w in list(np.eye(3))+[np.cross(d, e) for e in np.eye(3)]:
        n = abs(w).sum()
        if n > 1e-12: out += [w/n, -w/n]
    return out
NOR = [normals(s) for s in SEG]
HH = [[max(w@s[0], w@s[1]) for w in N] for s, N in zip(SEG, NOR)]
def dist(q): return min(max(0, max(w@q-h for w, h in zip(N, h_))) for N, h_ in zip(NOR, HH))
def dist_direct(q):                     # sup distance by breakpoints, to test the facet formula
    best = 9
    for a, b in SEG:
        d = b-a; r = a-q; ts = [0., 1.]
        for i in range(3):
            ts.append(-r[i]/d[i])
            for j in range(i):
                for g in (1, -1): ts.append(-(r[i]-g*r[j])/(d[i]-g*d[j]))
        ts = np.clip(ts, 0, 1); best = min(best, abs(r+ts[:, None]*d).max(1).min())
    return best
def solve(c, A, b, Aeq=None, beq=None, bounds=(None, None)):
    return linprog(c, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=beq, bounds=bounds, method="highs")
PATCH, CELLS = [], []
def bank():
    rng = np.random.default_rng(7)
    def hits(s, lo, hi):
        t0, t1 = 0., 1.
        for k in range(3):
            u, v = sorted(((lo[k]-s[0][k])/(s[1][k]-s[0][k]), (hi[k]-s[0][k])/(s[1][k]-s[0][k]))); t0 = max(t0, u); t1 = min(t1, v)
        return t0 <= t1
    def strict(W, h, lo, hi):           # margin of the strict region
        A = [np.r_[-w, 1] for w in W]+[np.r_[e, 1] for e in np.eye(3)]+[np.r_[-e, 1] for e in np.eye(3)]
        return -solve([0, 0, 0, -1], np.array(A), np.r_[[-x for x in h], hi, -lo]).fun
    def gap(W, h, lo, hi, e, s):        # least sup distance between the swept patch and a segment
        A = [np.r_[-w, 0, 0, 0] for w in W]; b = [-x for x in h]
        for k in range(3):
            row = np.zeros(6); row[k] = 1; row[3] = e[k]; row[4] = s[0][k]-s[1][k]
            for g in (1, -1): r = g*row; r[5] = -1; A.append(r); b.append(g*s[0][k])
        return solve([0]*5+[1], np.array(A), b, bounds=[(lo[k], hi[k]) for k in range(3)]+[(0, None), (0, 1), (0, None)]).fun
    def direction(W, h, lo, hi, non):
        cand = ([sum(W)] if W else [])+[(lo+hi)/2-V.mean(0)]+[rng.normal(size=3) for _ in range(400)]
        for e in cand:
            if abs(e[:2]).max() < 1e-3: e = e+np.array([.05, .02, 0])
            e = e/abs(e[:2]).max()
            if abs(e[2]) <= 6 and all(w@e >= .03 for w in W) and all(gap(W, h, lo, hi, e, SEG[j]) > 2e-3 for j in non): return e
    def build(lo, hi, depth=0):
        c = (lo+hi)/2; r = (hi-lo)*.53; L, U = c-r, c+r
        inc = [i for i in range(4) if hits(SEG[i], L, U)]; new = []
        ok = len(inc) <= 1 or (len(inc) == 2 and inc[1]-inc[0] == 1)
        if ok:
            for ch in itertools.product(*[range(len(NOR[i])) for i in inc]):
                W = [NOR[i][k] for i, k in zip(inc, ch)]; h = [HH[i][k] for i, k in zip(inc, ch)]
                if strict(W, h, L, U) < 1e-9: continue
                e = direction(W, h, L, U, [j for j in range(4) if j not in inc])
                if e is None: ok = False; break
                new.append((np.array(W).reshape(-1, 3), np.array(h), L, U, e))
        if ok: PATCH.extend(new); CELLS.append((L, U)); return
        assert depth < 15
        k = int(np.argmax(hi-lo)); m = (lo[k]+hi[k])/2; h2 = hi.copy(); h2[k] = m; l2 = lo.copy(); l2[k] = m
        build(lo, h2, depth+1); build(l2, hi, depth+1)
    build(np.full(3, -1.05), np.full(3, 2.05))
def depth_in_patches(q):
    best, arg = 0, None
    for k, (W, h, L, U, e) in enumerate(PATCH):
        m = min((q-L).min(), (U-q).min())
        if m > best and len(W): m = min(m, (W@q-h).min())
        if m > best: best, arg = m, k
    return best, arg
def coverage():
    rng = np.random.default_rng(3); worst = 0; lam = 9; n = 0
    for it in range(4000):
        s = SEG[rng.integers(4)]; g = s[0]+rng.random()*(s[1]-s[0])
        if it < 400: assert depth_in_patches(g)[0] < 1e-12
        q = g+10**rng.uniform(-6, .3)*rng.uniform(-1, 1, 3) if it % 3 else rng.uniform(-1, 2, 3)
        if (q < -1).any() or (q > 2).any(): continue
        d = dist(q); v = depth_in_patches(q)[0]; n += 1
        assert abs(d-dist_direct(q)) < 1e-9 and 0 < v <= d+1e-9
        worst = max(worst, d/v)
        if v < d-1e-9: lam = min(lam, v)
    say("2 bank: %d cells, %d contact fields. %d points off the graph all inside a patch; max dist/f %.1f; f = dist below %.4f" % (len(CELLS), len(PATCH), n, worst, lam))
    return lam

# ------------------------------------------------------------------ 3 yaw
def yaw(lam):
    rng = np.random.default_rng(5); B = 11.; n = len(PATCH)
    O = np.array([[100*B*(k-(n-1)/2), 0, 0] for k in range(n)]); C0 = abs(O).max()+10*B*max(1, max(abs(p[4][2]) for p in PATCH))+3
    def p(i, z): a, b = SEG[i]; t = min(1, max(0, (z-a[2])/(b[2]-a[2]))); return (a+t*(b-a))[:2]
    S = [(p(j, z0)-p(i, z0), p(j, z1)-p(i, z1)) for i in range(4) for j in range(4) for z0, z1 in ((0, .5), (.5, 1))]
    def d2(w, s):
        d = s[1]-s[0]; r = s[0]-w; ts = [0., 1.]
        for i in range(2):
            if abs(d[i]) > 1e-15: ts.append(-r[i]/d[i])
        for g in (1, -1):
            if abs(d[0]-g*d[1]) > 1e-15: ts.append(-(r[0]-g*r[1])/(d[0]-g*d[1]))
        ts = np.clip(ts, 0, 1); return abs(r+ts[:, None]*d).max(1).min()
    o = np.zeros(2); far = min(d2(o, s) for s in S if d2(o, s) > 1e-12)
    lines = [(s[1]-s[0])/abs(s[1]-s[0]).max() for s in S if d2(o, s) < 1e-12 and abs(s[1]-s[0]).max() > 1e-12]
    gap = lambda w: min(d2(w, (-10*u, 10*u)) for u in lines)
    d, k = max((gap(np.array([-k/8, 1.])), k) for k in range(-16, 17)); v = np.array([1., k/8, 0])
    L = max(30*C0/d, 400*B*n); R = max(100*(L*abs(v).max()+C0), 4*C0/(lam/2)); amax = 2/R
    def dU(th): c = -2*math.sin(th/2)**2; s = math.sin(th); return np.array([[c, -s, 0], [s, c, 0], [0, 0, 0]])
    ratio = min(min(d2(L*(dU(t)@v)[:2], s) for s in S)/(12*C0*abs(dU(t)).sum(1).max()) for t in np.linspace(-1, 1, 400)*amax)
    say("3 lever L %.1e, ring half-width R %.1e strokes, lever shift <= %.3f < %.2f, criterion ratio %.2f (needs > 1)" % (L, R, L*amax*abs(v).max(), far, ratio))
    def overlap(k, off, D, trans):      # interior overlap of the two actual rods of field k
        W, h, lo, hi, e = PATCH[k]; U = np.eye(3)+D; Aeq = np.zeros((3, 9))
        Aeq[:, :3] = -U/2; Aeq[:, 3:6] = -np.eye(3)/2; Aeq[:, 6] = -(U@e); Aeq[:, 7] = -e; A = []; b = []
        for z in (0, 3):
            for w, x in zip(W, h): r = np.zeros(9); r[z:z+3] = -w; r[8] = 1; A.append(r); b.append(-x)
            for i in range(3):
                for g, x in ((1, hi[i]), (-1, -lo[i])): r = np.zeros(9); r[z+i] = g; r[8] = 1; A.append(r); b.append(x)
        for c in (6, 7):
            for g, x in ((-1, 0), (1, 10*B)): r = np.zeros(9); r[c] = g; r[8] = 1; A.append(r); b.append(x)
        z = solve(np.r_[np.zeros(8), -1], np.array(A), b, Aeq, -(trans+D@(off+O[k])))
        return -z.fun if z.status == 0 else -1
    reg = -9
    for _ in range(6):
        s = SEG[rng.integers(4)]; q = s[0]+rng.random()*(s[1]-s[0])
        reg = max(reg, max(overlap(k, np.zeros(3), np.zeros((3, 3)), q) for k in range(n)))
    bad = 0
    for _ in range(200):
        D = dU(amax*rng.choice([-1, 1])*10**rng.uniform(-3, 0)); i = rng.integers(4); a, b = SEG[i]; z = a[2]+rng.random()*(b[2]-a[2])
        q = np.r_[p(i, z), z]-rng.choice([0, .5, 1])*L*(D@v)
        vals = [depth_in_patches(q+D@(s*L*v)) for s in (0, 1)]; s = int(vals[1][0] > vals[0][0])
        bad += not overlap(vals[s][1], s*L*v, D, q) > 0
    say("3 registered poses: largest overlap over all rods %.1e. 200 yawed poses hugging the graph: %d without a real overlap" % (abs(reg), bad))
    return L*v, R, lambda k, q: overlap(k, np.zeros(3), np.zeros((3, 3)), q)

# ------------------------------------------------------------------ 9 the whole device
def layout(Lv, R, overlap):
    B = 11.; n = len(PATCH); H = 10*B*max(abs(p[4][2]) for p in PATCH)+10*B+1; P = []
    for W, h, lo, hi, e in PATCH:
        A = np.r_[np.eye(3), -np.eye(3), -W]; b = np.r_[hi, -lo, -h]
        r = solve([0, 0, 0, -1], np.c_[A, np.linalg.norm(A, axis=1)], b, bounds=[(None, None)]*3+[(0, None)])
        P.append(HalfspaceIntersection(np.c_[A, -b], r.x[:3]).intersections)
    O = np.array([[100*B*k, 0, 0] for k in range(n)]); O = np.r_[O, O+Lv]
    def body(g):                        # g = -1 plate (lower), +1 bar (upper); bounding boxes of all pieces
        out = []; zi = g*(H+30*B)
        for f in range(2*n):
            Q_, e = g*P[f % n]/2+O[f], g*B*PATCH[f % n][4]; end = np.r_[Q_+9*e, Q_+10*e]; flat = end.copy(); flat[:, 2] = g*H
            for nm, X in (("rod", np.r_[Q_, Q_+10*e]), ("joint", np.r_[end, flat])): out.append((nm, f, X.min(0), X.max(0)))
        add = lambda nm, lo, hi: out.append((nm, -1, np.array(lo, float), np.array(hi, float)))
        lo, hi = O.min(0)-20*B, O.max(0)+20*B; add("backing", [lo[0], lo[1], g*H-B], [hi[0], hi[1], g*H+B])
        z = sorted([g*H, zi+8*g*B]); add("post", [-.25, -.25, z[0]], [.25, .25, z[1]]); add("bridge", [-.5, -.5, zi-.5], [.5, .75*R, zi+.5])
        for x0, y0, x1, y1 in ((-R, -R, -R/2, R), (R/2, -R, R, R), (-R, -R, R, -R/2), (-R, R/2, R, R)): add("ring", [x0, y0, zi-1], [x1, y1, zi+1])
        return out, zi
    (plate, z0), (bar, z1) = body(-1), body(1); shell = []; w = R+3*B; c = (-R/3, R/3)*2
    for (x0, x1, y0, y1), za, zb in ((c, z0-4*B, z0-1), ((-R, R+1, -R, R+1), z0-1, z0+1), (c, z0+1, z1-2), ((-R, R, -R, R), z1-2, z1+1), (c, z1+1, z1+4*B)):
        for a, b in (((-w, -w), (x0, w)), ((x1, -w), (w, w)), ((-w, -w), (w, y0)), ((-w, y1), (w, w))): shell.append(("shell", -1, np.r_[a, za], np.r_[b, zb]))
    def meet(X, s, Y, t):               # pairs whose bounding boxes overlap in all three directions
        xl, xh, yl, yh = [np.array([p[j] for p in Z]) for Z in (X, Y) for j in (2, 3)]; out = []
        for i in range(0, len(X), 200):
            g = np.minimum((xh[i:i+200]+s)[:, None], yh+t)-np.maximum((xl[i:i+200]+s)[:, None], yl+t); out += [(i+u, v) for u, v in np.argwhere((g > 1e-6).all(2))]
        return out
    rng = np.random.default_rng(1); worst = -9; pairs = 0
    for it in range(12):
        a, b = SEG[rng.integers(4)]; q = a+[0, 1, rng.random()][it % 3]*(b-a); s, t = q*[1, 1, 0], q*[0, 0, -1]; m = meet(plate, s, bar, t); pairs += len(m)
        assert all(plate[i][0] == "rod" == bar[j][0] and plate[i][1] == bar[j][1] for i, j in m) and not meet(plate, s, shell, 0) and not meet(bar, t, shell, 0)
        worst = max([worst]+[overlap(plate[i][1] % n, q) for i, j in m if plate[i][1] < n])
    for X, d in ((plate, (-1e-3, 0, 0)), (plate, (1.001, 0, 0)), (plate, (0, -1e-3, 0)), (plate, (0, 1.001, 0)), (plate, (0, 0, 1e-3)), (plate, (0, 0, -1e-3)),
                 (bar, (1e-3, 0, 0)), (bar, (-1e-3, 0, 0)), (bar, (0, 1e-3, 0)), (bar, (0, -1e-3, 0)), (bar, (0, 0, 1e-3)), (bar, (0, 0, -1.001))): assert meet(X, np.array(d), shell, 0)
    vol = lambda a, b: (np.minimum(a[3], b[3])-np.maximum(a[2], b[2])).min()
    for X in (plate, bar):              # joins: joints reach the backing mid-plane inside its outline, the rest overlap in volume
        D = {nm: [p for p in X if p[0] == nm] for nm in ("joint", "backing", "post", "bridge", "ring")}; k = D["backing"][0]
        assert all((p[2][:2] > k[2][:2]).all() and (p[3][:2] < k[3][:2]).all() for p in D["joint"]) and min(vol(D["post"][0], k), vol(D["post"][0], D["bridge"][0])) > .4
        assert max(vol(D["bridge"][0], r) for r in D["ring"]) > .9 and all(vol(D["ring"][i], D["ring"][j]) > 1 for i in (0, 1) for j in (2, 3))
    say("9 whole device: %d pieces per mover, 12 registered poses, only %d rod pairs of equal fields have overlapping boxes, largest true overlap %.1e; 12 moves out of the allowed boxes all hit the shell" % (len(plate), pairs, abs(worst)))

# ------------------------------------------------------------------ 4 levels
def levels():
    """Orientation fixed, relative displacement only. Every facet of every rod gets its own random rate."""
    def verts(A, b):
        r = solve([0, 0, 0, -1], np.c_[A, np.linalg.norm(A, axis=1)], b, bounds=[(None, None)]*3+[(0, None)])
        return None if r.status or r.x[3] < 1e-9 else HalfspaceIntersection(np.c_[A, -b], r.x[:3]).intersections
    def hrep(P):
        E = np.unique(ConvexHull(P).equations.round(10), axis=0); s = abs(E[:, :3]).sum(1); return E[:, :3]/s[:, None], -E[:, 3]/s
    rng = np.random.default_rng(23); ROD = []
    for W, h, lo, hi, e in PATCH:
        P = verts(np.r_[np.eye(3), -np.eye(3), -W], np.r_[hi, -lo, -h]); A, b = hrep(np.r_[P/2, P/2+6*e])
        ROD.append((A, b, rng.uniform(1, 2, len(b)), rng.uniform(1, 2, len(b))))
    def obstacles(e):
        out = []
        for A, b, l1, l2 in ROD:
            U, L = verts(A, b-e*l1), verts(A, b-e*l2)
            if U is not None and L is not None: out.append(hrep((U[:, None]+L[None]).reshape(-1, 3)))
        return out
    at = lambda i, z: SEG[i][0]+(z-SEG[i][0][2])/(SEG[i][1][2]-SEG[i][0][2])*(SEG[i][1]-SEG[i][0])
    def section(OB, c, half, ng):       # free set of the level through c in the square of half side `half`
        off = np.linspace(-half, half, ng); X, Y = np.meshgrid(off, off, indexing="ij")
        P = np.c_[c[0]+X.ravel(), c[1]+Y.ravel(), np.full(X.size, c[2])]; free = np.ones(len(P), bool)
        for A, bb in OB:
            if ((bb-A@c)+half*(abs(A[:, 0])+abs(A[:, 1])) > 0).all(): free &= ~((bb-P@A.T) > 1e-12).all(1)
        return label(free.reshape(X.shape), np.ones((3, 3)))
    for e in (.004, .002, .001):
        OB = obstacles(e); merged = []; extra = []; zs = np.r_[np.linspace(.004, .996, 125), 1-np.linspace(.5, 25, 50)*e]
        for z in np.unique(zs):
            c1, c2 = at(0 if z <= .5 else 1, z), at(3 if z <= .5 else 2, z); gap = abs(c1-c2).max()
            if gap > 30*e:              # strands far apart: one component each expected
                if max(section(OB, c, 14*e, 57)[1] for c in (c1, c2)) > 1: extra.append(z)
            else:                       # one joint square: two components expected, one per strand
                half = gap/2+8*e; ng = 2*int(2*half/e)+1; lab, k = section(OB, (c1+c2)/2, half, ng)
                px = lambda c: tuple(int(round((c[j]-(c1+c2)[j]/2+half)/(2*half)*(ng-1))) for j in (0, 1))
                if lab[px(c1)] == lab[px(c2)]: merged.append(z)
                elif k > 2: extra.append(z)
        say("4 trim %.3f: strands merged from height 1-%.1f trims; other levels with an extra component: %s" % (e, (1-min(merged))/e if merged else 0, [round(float(z), 4) for z in extra]))
    for e in (.002, .001, .0005):
        OB = obstacles(e); r = {o: section(OB, at(1, .87661+o*e), 6*e, 121) for o in (3.5, 4., 4.5)}
        say("4 strand 2, trim %.4f: components at height .87661 + 3.5, 4, 4.5 trims:" % e, [k for l, k in r.values()], " size of the extra one in trims^2: %.2f" % min((r[4.][0] == j).sum()*.01 for j in range(1, r[4.][1]+1)))

# ------------------------------------------------------------------ 5 E2 theorem 1
def raydist(c, e, seg):                 # exact least sup distance between the ray and the segment
    a, b = seg; d = sub(b, a); r = sub(c, a)
    def inner(s):
        v = [r[k]-s*d[k] for k in range(3)]; T = [Q(0)]
        for i in range(3):
            if e[i]: T.append(-v[i]/e[i])
            for j in range(3):
                for g in (1, -1):
                    if e[i]-g*e[j]: T.append((g*v[j]-v[i])/(e[i]-g*e[j]))
        return min(max(abs(v[k]+t*e[k]) for k in range(3)) for t in T if t >= 0)
    rows = [(g*r[k], -g*d[k], g*e[k]) for k in range(3) for g in (1, -1)]; cand = {Q(0), Q(1)}
    for A, B in itertools.combinations(rows, 2):
        if A[1]-B[1]: cand.add((B[0]-A[0])/(A[1]-B[1]))
    for A, B, C in itertools.combinations(rows, 3):
        a1, a2, b1, b2 = A[1]-B[1], A[2]-B[2], A[1]-C[1], A[2]-C[2]; det = a1*b2-a2*b1
        if det: cand.add(((B[0]-A[0])*b2-(C[0]-A[0])*a2)/det)
    return min(inner(s) for s in cand if 0 <= s <= 1)
def special_rods():
    random.seed(11); total = 0
    def accepts(tr, c, e):              # the test lane_plate.field applies to a direction
        for a, b in tr:
            w = cross(sub(a, c), sub(b, c))
            if not any(w): w = cross(sub(a, c), (1, 0, 0))
            if not any(w): w = cross(sub(a, c), (0, 1, 0))
            if abs(dot(w, e))*8*len(tr) < max(map(abs, w)): return False
        return True
    for n, rows in [(1, ((1,),)), (2, ((2, 1),)), (2, ((None, 2),)), (3, ((2, 3, 1), (None, None, 3))), (5, ((None,)*4+(5,),))]:
        tr = compile_tracks(rows, n); m = len(tr); de = Q(1, 8); h = de/(384*m); w = 24*m*h; y0 = Q(6*(n+1)); loops = []
        for i in range(1, n+1):
            p = [(Q(0), y0-w, Q(4*i)), (Q(0), y0-w, 4*i-2*w), (Q(0), y0+w, 4*i-2*w), (Q(0), y0+w, Q(4*i))]; loops += list(zip(p, p[1:]+p[:1]))
        ks = list(range(1-2*m, 2*m, 2)); N = 2*m-1
        for i in range(1, n+1):
            c = (-84*m*h, y0, 4*i-192*m*h); e = (Q(1, 2), Q(0), Q(1))
            assert not any(inside(s, c, de/2) for s in tr) and accepts(tr, c, e) and min(raydist(c, e, s) for s in tr+tuple(loops)) >= 8*m*h
            # the nearest direction of the tested 2m by 2m grid also threads the loop
            g = (Q(min(ks, key=lambda k: abs(Q(k, N)-Q(1, 2))), N), Q(1, N), Q(1)); t = 168*m*h
            cc = (round(-g[0]*t/h)*h, round((y0-g[1]*t)/h)*h, c[2])
            assert not any(inside(s, cc, de/2) for s in tr) and accepts(tr, cc, g) and min(raydist(cc, g, s) for s in tr+tuple(loops)) >= 4*h
        for _ in range(20):             # ordinary centres: an accepted grid direction that misses every loop
            A = 192*m; x, z = random.choice([(random.randint(-A, A), random.choice([A, -A])), (random.choice([A, -A]), random.randint(-A, A))])
            c = (x*h, y0+random.randint(-A//2, A//2)*h, 4*random.randint(1, n)+z*h)
            if any(inside(s, c, de/2) for s in tr): continue
            assert any(accepts(tr, c, e) and all(raydist(c, e, s) >= 4*h for s in loops) for e in ((Q(random.choice(ks), N), Q(random.choice(ks), N), Q(1)) for _ in range(4000)))
            total += 1
    say("5 special rods: miss tracks and loops by 8mh, pass the code's own acceptance test, and a tested grid direction also threads each loop; ordinary centres rerouted on the grid:", total)

# ------------------------------------------------------------------ 6 comb for raw x on exact_rods
def comb():
    random.seed(2); eps = .1; count = 0
    def dseg(q, s):
        d = [s[1][k]-s[0][k] for k in range(3)]; r = [s[0][k]-q[k] for k in range(3)]; T = [0., 1.]
        for i in range(3):
            if d[i]: T.append(-r[i]/d[i])
            for j in range(i):
                for g in (1, -1):
                    if d[i]-g*d[j]: T.append(-(r[i]-g*r[j])/(d[i]-g*d[j]))
        return min(max(abs(r[k]+min(1, max(0, t))*d[k]) for k in range(3)) for t in T)
    mix = lambda a, b, t: (a[0]+t*(b[0]-a[0]), a[1]+t*(b[1]-a[1]), tuple((u[0]+t*(v[0]-u[0]), u[1]+t*(v[1]-u[1])) for u, v in zip(a[2], b[2])))
    for tables in ([((2, 1),)], [((2, 1), (1, None)), ((1, 3, 2), (3, None, 1))]):
        n = max(len(t[0]) for t in tables); tr = [compile_tracks(t, n) for t in tables]; S = 12*(n+1); L = 12*n+4
        legal = lambda m: all(min(dseg((m[0], m[1]-p, z), s) for s in T) <= eps+1e-9 for (p, z), T in zip(m[2], tr))
        def prof(i, j, x):
            return ((0., 4.*i) if x <= 2 else ((x-2)*i/n, 4.*i) if x <= 2+4*n else (4.*i, 4*i+(x-2-4*n)*(j-i)/n) if x <= 2+8*n
                    else (4.*i-(x-2-8*n)*i/n, 4.*j) if x <= L-2 else (0., 4.*j))
        for _ in range(250):
            a = random.randrange(len(tables[0])); I = [random.choice([k for k, v in enumerate(t[a], 1) if v]) for t in tables]; J = [t[a][i-1] for t, i in zip(tables, I)]
            ret = random.randrange(2); left = random.random() < .5
            s = lambda x, r=ret: (x, float((2*a+r)*S), tuple((0., 4.*j) if r else prof(i, j, x) for i, j in zip(I, J)))
            x = random.choice([random.uniform(eps, 1.3), random.uniform(L-1.3, L-eps), random.uniform(eps, L-eps)]); b = s(x)
            for _ in range(200):
                m = (x, b[1]+random.uniform(-2*eps, 2*eps), tuple((p+random.uniform(-eps, eps), z+random.uniform(-eps, eps)) for p, z in b[2]))
                if legal(m): break
            else: continue
            start = (0., 0., tuple((0., 4.*k) for k in (J if ret else I))) if left else s(L-eps, 1-ret)
            e0 = eps if left else L-eps; rem = abs(x-e0); m1 = mix(m, b, min(1, rem/(1-eps)))
            mid = [(e0+(x-e0)*k/40, m1[1], m1[2]) for k in range(41)] if rem <= 1-eps else [s(e0+(x-e0)*k/40) for k in range(41)]
            P = [mix(start, mid[0], k/10) for k in range(11)]+mid+[mix(mid[-1], m, k/10) for k in range(11)]
            assert all(map(legal, P)) and all((1 if left else -1)*(v[0]-u[0]) >= -1e-9 for u, v in zip(P, P[1:])); count += 1
    say("6 combing paths legal and monotone in x:", count)

# ------------------------------------------------------------------ 7 and 8
def small():
    def sup(f):
        lo, hi = 0., .1
        for _ in range(60): lo, hi = ((lo+hi)/2, hi) if f((lo+hi)/2) else (lo, (lo+hi)/2)
        return lo
    tray = lambda c, x: 10*(c+math.sqrt(1-c*c))+x
    a = sup(lambda g: tray(1-g/5, 0) <= 11); b = sup(lambda g: tray(1-g/5, g) <= 11)
    r = [tray(1-(a-x)/5, x) for x in np.linspace(0, a, 200)]
    say("7 burr: infinitely many components below 2g for g < %.5f; the merging step as written only for g <= %.5f; shrinking the angle while x rises keeps the tray bound: max %.5f <= 11" % (a, b, max(r)))
    def safe(parity, closed):           # exact rational breakpoints; j half turns, nominal 5j, true 4j+1
        js = [j for j in range(2 if parity == 0 else 1, 60) if j % 2 == parity]; out = []
        pts = sorted({Q(0)}|{Q(5*j) for j in js}|{Q(4*j+1) for j in js}); pts = [p for p in pts if p <= 120]
        for p, q in zip(pts, pts[1:]):
            for name, b in (("{%s}" % p, p), ("(%s,%s)" % (p, q), (p+q)/2)):
                true = [j for j in js if 4*j+1 < b or (4*j+1 == b and (closed or j == 1))]
                if true == [j for j in js if 5*j <= b]: out.append(name)
        return " ".join(out)
    for par, nm in ((1, "left seat to right seat"), (0, "seat to itself")):
        for cl in (True, False): say("8 puck, nominal price 5j, %s, %s: safe budgets" % (nm, "contact allowed" if cl else "contact forbidden"), safe(par, cl))

if __name__ == "__main__":
    rings(); bank(); lam = coverage(); layout(*yaw(lam)); special_rods(); small(); comb(); levels(); say("done")
