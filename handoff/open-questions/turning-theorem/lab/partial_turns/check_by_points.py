"""Second, independent map of a layout. It uses no formula for the stops.

The surface is covered with a fine net of points. Points on the same side of every cut that hang together form a piece.
A turn is tried at every quarter degree. Where no piece seems to be cut, the angle is refined until the marks that lie
exactly on the cuts fit to one part in a million. Every angle found this way is a stop. Nothing is assumed about equal
distances, and the pieces are not taken from explore.cpp.

python3 check_by_points.py NAME [NAME ...]     layouts from layouts.py
"""
import math, os, sys, collections
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from scipy.spatial import cKDTree


def turn(ball, c, t):
    C, S = math.cos(t), math.sin(t)
    if not ball:
        return np.array([[C, -S, c[0]-C*c[0]+S*c[1]], [S, C, c[1]-S*c[0]-C*c[1]], [0, 0, 1]])
    K = np.array([[0, -c[2], c[1]], [c[2], 0, -c[0]], [-c[1], c[0], 0]])
    return np.eye(3)+S*K+(1-C)*K@K


class Board:
    def __init__(self, kind, cuts, stored=(), glue=(), paint=None, h=None, **_):
        self.ball = kind == 'ball'; self.paint = paint
        C = np.array([c[:-1] for c in cuts], float); r = np.array([c[-1] for c in cuts], float)
        if self.ball: C /= np.linalg.norm(C, axis=1)[:, None]; r = np.radians(r)
        else: C = np.c_[C, np.ones(len(C))]
        self.n = len(C); self.C, self.r = C, r
        ex = [(turn(self.ball, C[j], math.radians(a))@C[k], r[k], j) for k, j, a in stored]
        h = h or 0.02; self.h = h
        # net of points
        if self.ball:
            N = int(4*math.pi/h**2); i = np.arange(N)+.5; z = 1-2*i/N; p = math.pi*(1+5**.5)*i
            P = np.c_[np.sqrt(1-z*z)*np.cos(p), np.sqrt(1-z*z)*np.sin(p), z]
        else:
            lo, hi = C[:, :2].min(0)-r.max()-3*h, C[:, :2].max(0)+r.max()+3*h
            X, Y = np.meshgrid(np.arange(lo[0], hi[0], h), np.arange(lo[1], hi[1], h)); P = np.c_[X.ravel(), Y.ravel(), np.ones(X.size)]
        F = np.c_[tuple([self.side(P, k) for k in range(self.n)]+[np.where(self.side(P, j) > 0, r0-self.dist(P, c), 9.) for c, r0, j in ex])]
        # a stored cut counts only inside its own disc, so outside it gets a fixed value
        keep = np.abs(F).min(1) > .7*h; P, F = P[keep], F[keep]; S = F > 0
        T = cKDTree(P); pairs = T.query_pairs(1.75*h if self.ball else 1.5*h, output_type='ndarray')
        pairs = pairs[(S[pairs[:, 0]] == S[pairs[:, 1]]).all(1)]
        from scipy.sparse import coo_matrix; from scipy.sparse.csgraph import connected_components
        nc, lab = connected_components(coo_matrix((np.ones(len(pairs)), (pairs[:, 0], pairs[:, 1])), shape=(len(P), len(P))), directed=False)
        named = collections.defaultdict(list); size = np.bincount(lab)
        for c in range(nc):
            i = np.flatnonzero(lab == c)[0]
            if size[c] >= 3: named[''.join(str(k) for k in range(self.n) if S[i, k])].append(c)
        self.tiny = int((size < 3).sum())
        up = list(range(nc))
        def fd(x):
            while up[x] != x: x = up[x]
            return x
        for a, b in glue: up[fd(named[a][0])] = fd(named[b][0])
        lab = np.array([fd(x) for x in range(nc)])[lab]
        ids = [c for c in dict.fromkeys(lab) if (lab == c).sum() >= 3]
        mv = [c for c in ids if S[lab == c][:, :self.n].any()]; fx = [c for c in ids if c not in mv]
        self.moving = len(mv); self.fixed = len(fx)
        self.pts = [P[lab == c] for c in mv+fx]; self.cen = [p.mean(0) for p in self.pts]
        self.color = [next((v for s, v in (paint or {}).items() if fd(named[s][0]) == c), 0) for c in mv]
        # marks exactly on the cuts, owned by the piece on each side
        self.marks = [[] for _ in self.pts]; T = cKDTree(P); own = {c: i for i, c in enumerate(mv+fx)}
        allc = [(C[k], r[k], None) for k in range(self.n)]+ex
        for c, r0, j in allc:
            u = np.cross(c, [.3, .5, .81]) if self.ball else np.array([1., 0, 0]); u = u/np.linalg.norm(u)
            base = math.cos(r0)*c+math.sin(r0)*u if self.ball else c+r0*u
            for t in np.arange(0, 2*math.pi, h/2):
                R = turn(self.ball, c, t); q = R@base
                if j is not None and self.side(q[None], j)[0] < 1e-9: continue
                for s in (-1, 1):
                    rr = r0+s*1.6*h; x = R@(math.cos(rr)*c+math.sin(rr)*u if self.ball else c+rr*u)
                    sx = [self.side(x[None], k)[0] for k in range(self.n)]+[(r1-self.dist(x[None], c1)[0]) if self.side(x[None], j1)[0] > 0 else 9. for c1, r1, j1 in ex]
                    if min(map(abs, sx)) < 1.3*h: continue      # too near a corner to tell whose mark it is
                    d, i = T.query(x)
                    if d < 1.5*h and lab[i] in own and (S[i] == (np.array(sx) > 0)).all(): self.marks[own[lab[i]]].append(q)
        self.marks = [np.array(m).reshape(-1, 3) for m in self.marks]
        self.cross = [[j for j in range(self.n) if j != k and abs(r[j]-r[k]) < self.dist(C[j:j+1], C[k])[0] < min(r[j]+r[k], (2*math.pi if self.ball else 99)-r[j]-r[k])] for k in range(self.n)]
        self.pose = [np.eye(3)]; self.near = {}; self.near[self._h(np.eye(3))[0]] = [0]; self.sc = {}; self.stops = {}; self.tc = {}

    def dist(self, P, c):
        return np.arctan2(np.linalg.norm(np.cross(P, c), axis=1), P@c) if self.ball else np.hypot(P[:, 0]-c[0], P[:, 1]-c[1])

    def side(self, P, k): return self.r[k]-self.dist(P, self.C[k])

    def _h(self, M):
        v = round(float((M.ravel()*np.array([.31, .47, .83, .59, .71, .97, 1.13, .29, .41])).sum())/1e-3); return (v, v-1, v+1)

    def pid(self, M):
        for b in self._h(M):
            for i in self.near.get(b, []):
                if np.abs(self.pose[i]-M).max() < 1e-4: return i
        self.pose.append(M); self.near.setdefault(self._h(M)[0], []).append(len(self.pose)-1); return len(self.pose)-1

    def where(self, p, ps, k):          # 1 inside, 0 outside, 2 cut
        x = self.sc.get((p, ps, k))
        if x is None:
            M = self.pose[ps]; f = self.side(self.pts[p]@M.T, k); m = self.side(self.marks[p]@M.T, k) if len(self.marks[p]) else np.zeros(1)
            a, b = (f > .1*self.h).any() or (m > 1e-4).any(), (f < -.1*self.h).any() or (m < -1e-4).any()
            x = 2 if a and b else 1 if a else 0; self.sc[p, ps, k] = x
        return x

    def find(self, j, inside):          # every stop of disc j with these contents: {k: [angles]}
        key = (j, inside)
        if key in self.stops: return self.stops[key]
        out = {}; c = self.C[j]; grid = np.radians(np.arange(0, 360, .25)); ca, sa = np.cos(grid), np.sin(grid)
        for k in self.cross[j]:
            ok = np.ones(len(grid), bool); parts = []
            for p, ps in inside:
                X = self.pts[p]@self.pose[ps].T; parts.append(self.marks[p]@self.pose[ps].T)
                # only the turned position matters: write side as a function of the angle
                if self.ball:
                    a = (X@c); q = X-np.outer(a, c); w = np.cross(c, q); u = self.C[k]
                    f = np.outer(q@u, ca)+np.outer(w@u, sa)+(a*(c@u))[:, None]-math.cos(self.r[k])
                    tol = .35*self.h*math.sin(self.r[k])
                else:
                    q = X[:, :2]-c[:2]; d = self.C[k, :2]-c[:2]; w = np.c_[-q[:, 1], q[:, 0]]
                    f = self.r[k]**2-((q**2).sum(1)+d@d)[:, None]+2*(np.outer(q@d, ca)+np.outer(w@d, sa)); tol = .7*self.h*self.r[k]
                ok &= ~((f > tol).any(0) & (f < -tol).any(0))
            if ok.all(): continue
            def bad(t):
                R = turn(self.ball, c, t); w = 0
                for m in parts:
                    if len(m): f = self.side(m@R.T, k); w = max(w, min(f.max(), -f.min()))
                return w
            s = int(np.flatnonzero(~ok)[0]); run = []; good = []
            for i in list(range(s, s+len(grid)+1)):
                if ok[i % len(grid)]: run.append(math.radians(.25*i))
                elif run:
                    a, b = run[0]-.005, run[-1]+.005; run = []
                    xs = np.linspace(a, b, max(5, int((b-a)/.002))); v = [bad(x) for x in xs]; i0 = int(np.argmin(v)); a, b = xs[max(0, i0-1)], xs[min(len(xs)-1, i0+1)]
                    for _ in range(60):
                        m1, m2 = a+(b-a)*.382, a+(b-a)*.618
                        if bad(m1) < bad(m2): b = m2
                        else: a = m1
                    if bad((a+b)/2) < 1e-6: good.append(((a+b)/2) % (2*math.pi))
            out[k] = good
        self.stops[key] = out; return out

    def explore(self, cap=10**6):
        P = self.moving; start = (0,)*P
        def region(p, ps):
            # unlabeled: what the piece covers, told by its marks' middle and spread (moments do not depend on labels)
            M = self.pose[ps]; m = np.r_[self.pts[p]]@M.T; c = m.mean(0); q = m-c; return tuple(np.round(np.r_[c, len(m)*0, (q[:, 0]**2).mean(), (q[:, 1]**2).mean(), (q[:, 0]*q[:, 1]).mean()]/(.35*self.h)))
        def key(s):
            if self.paint is None: return s
            return tuple(sorted((self.shape_id(p, s[p]), self.color[p]) for p in range(P)))
        seen = {key(start): 0}; st = [start]; dep = [0]; full = []; stop = []; E = []
        fixed_ok = [all(self.where(p, 0, k) != 2 for p in range(P, len(self.pts))) for k in range(self.n)]
        i = 0
        while i < len(st) and len(st) <= cap:
            s = st[i]; op = [fixed_ok[k] and all(self.where(p, s[p], k) != 2 for p in range(P)) for k in range(self.n)]; full.append(all(op))
            stop.append(any(op[j] and op[k] for j in range(self.n) for k in self.cross[j]))
            for j in range(self.n):
                if not op[j]: continue
                ins = tuple((p, s[p]) for p in range(P) if self.where(p, s[p], j) == 1); angs = []
                for k, L in self.find(j, ins).items():
                    for a in L:
                        if min(a, 2*math.pi-a) > 1e-4 and all(abs(a-b) > 1e-4 for b in angs): angs.append(a)
                for a in angs:
                    t = list(s)
                    for p, ps in ins:
                        z = (ps, j, round(a*2000)); v = self.tc.get(z)
                        if v is None: v = self.tc[z] = self.pid(turn(self.ball, self.C[j], a)@self.pose[ps])
                        t[p] = v
                    t = tuple(t)
                    if t == s: continue
                    y = key(t)
                    if y not in seen: seen[y] = len(st); st.append(t); dep.append(dep[i]+1)
                    E.append((i, seen[y], j, math.degrees(a)))
            i += 1
        self.states, self.edges, self.depth, self.stop = st, E, dep, stop
        at = [d for d, z in zip(dep, stop) if z]
        return dict(pieces=P, fixed=self.fixed, listed=len(st), positions=sum(stop), complete=int(i == len(st)), depth=max(at), allopen=sum(full), layers=[c for _, c in sorted(collections.Counter(at).items())])

    def shape_id(self, p, ps):
        """A number for the place a piece covers, equal for look-alike pieces. Two places agree when their point clouds do."""
        z = (p, ps)
        if not hasattr(self, 'places'): self.places = []; self.pl = {}
        if z in self.pl: return self.pl[z]
        M = self.pose[ps]; X = self.marks[p]@M.T; X = X if len(X) else self.pts[p]@M.T
        for i, T in enumerate(self.places):
            if T.n and abs(T.n-len(X)) <= .1*T.n+6 and T.query(X)[0].max() < 1.2*self.h and cKDTree(X).query(T.data)[0].max() < 1.2*self.h: self.pl[z] = i; return i
        self.places.append(cKDTree(X)); self.pl[z] = len(self.places)-1; return len(self.places)-1


if __name__ == '__main__':
    from layouts import LAYOUTS, run
    names = sys.argv[1:] or ['three_colors', 'heart', 'three_arms', 'house:shapes', 'egg:shapes']
    for name in names:      # NAME:shapes forgets which piece is which
        base = name.split(':')[0]; L = dict(LAYOUTS[base])
        if ':' in name: L['paint'] = {}
        a = Board(**L).explore(); b, m = run(True, **L)
        b['layers'] = [c for _, c in sorted(collections.Counter(d for d, s in zip(m['depth'], m['stop']) if s).items())]
        same = all(a[k] == b[k] for k in ('pieces', 'fixed', 'listed', 'positions', 'depth', 'allopen', 'layers'))
        print(name, a, 'AGREES' if same else ('DIFFERS', {k: b[k] for k in a if k in b}), flush=True)
