"""Referee R3, independent numerical test of Proposition B of NOTE.md for N = RP^2, RP^3, L(3,1), S^3/Q8 (and S^3/2I on request).

Nothing here is taken from the author's script.  The construction tested is the one in Section 2:
  * chart controls T^j_v, v = (v_g), on translates gU_j of gnomonic cubes (these charts DO extend past the closed cube);
  * controls c : S(V) -> C equivariant, defined and continuous on the WHOLE sphere, with P_{gc} = g P_c g^-1;
  * reading E = M x_G V -> open cone on N,  [m,w] -> [ [P_{c(w/|w|)} m], |w| ];
  * Theta[m,u] = ([P_{c(u)}m], .), using an explicit orthogonal trivialisation of M x_G V.
M is the unit sphere of the quaternions H (or of Im H for RP^2), G a finite group of unit quaternions acting by left
multiplication, V = H^2 with left multiplication.  The bundle M x_G V is trivialised by [y,u] -> ([y], y^-1 u).
For spheres Lemma C has a short explicit form: A = unit disc bundle of TM, alpha(m,v) = controls carrying m along the
geodesic of length pi|v| in direction v.  A_m = disc of T_mM, q_m = exp_m(pi .) collapses the boundary sphere to -m, so all
fibers are connected.  A sits equivariantly in S(V) by (m,v) -> (m,v)/sqrt(1+|v|^2) and is NOT all of S(V).

Checked, with the reading evaluated by a separate routine on randomly changed representatives [hm,hw]:
 (1) Theta is a bijection over N, well defined on classes, and c, P, T are equivariant;
 (2) a path whose zero set is a Cantor set stage (plus optional extra intervals), with directions winding through the bad
     point -m_* on every dyadic scale on both sides of every gap, has a lift with |m(t)-m_*| <= rho(t) on every gap;
 (3) both ends prescribed at random: off-tip poses with sphere coordinate outside every A_m, or tip poses;
 (4) Theta^-1 (hence c and the joins) is continuous: zooming repeatedly into the largest jump along random great circles of
     S(V) gives jumps proportional to the interval, down to rounding noise.
The tolerance in Lemma A is rho/L.  The proof only says "close enough, by uniform continuity of (c,y) -> P_c^-1 y"; for the
Poincare sphere S^3/2I the value L = 100 is NOT enough (ratio 3.9) and L = 1000, 10000 give ratios .08, .007.
Usage: python3 D1_review_R3_propB.py [names...]      (names: RP2 RP3 L31 Q8 2I RP2xRP2)"""
import sys
import time
import numpy as np

rng = np.random.default_rng(20270101)


def qm(a, b):
    a, b = np.broadcast_arrays(a, b)
    w, x, y, z = np.moveaxis(a, -1, 0)
    p, q, r, s = np.moveaxis(b, -1, 0)
    return np.stack([w*p-x*q-y*r-z*s, w*q+x*p+y*s-z*r, w*r-x*s+y*p+z*q, w*s+x*r-y*q+z*p], -1)


def conj(a):
    return a * np.array([1, -1, -1, -1.0])


def nrm(a):
    return np.linalg.norm(a, axis=-1, keepdims=True)


def closure(gens):
    G = [np.array([1, 0, 0, 0.0])]
    grew = True
    while grew:
        grew = False
        for g in list(G):
            for h in gens:
                p = qm(g, h)
                if min(np.linalg.norm(p - k) for k in G) > 1e-9:
                    G.append(p); grew = True
    return np.array(G)


class Space:
    """M, G, charts.  a = half side of the gnomonic cube; core radii s0 < s1 < 2 in the cube coordinate of size 2."""

    def __init__(self, name):
        self.name = name
        I = np.eye(4)
        phi = (1 + 5 ** .5) / 2
        gens = {"RP2": [-I[0]], "RP3": [-I[0]], "L31": [np.array([-.5, 3 ** .5 / 2, 0, 0])], "Q8": [I[1], I[2]],
                "2I": [np.array([.5, .5, .5, .5]), np.array([phi, 1, 1 / phi, 0]) / 2]}[name]
        self.G = closure(gens)
        self.im = name == "RP2"
        self.n = 2 if self.im else 3
        self.a = {"RP2": 1.7, "RP3": 1.7, "L31": .95, "Q8": .57, "2I": .187}[name]
        self.s0, self.s1 = 1.5, 1.8          # then cutoff/f <= 4 everywhere, so steps of size .2 use |v| <= .8
        if name in ("RP2", "RP3"):
            self.P = I[1:] if self.im else I
        else:
            self.P = self.greedy()
        F = []
        for p in self.P:
            B = np.linalg.svd(p[None, :])[2][1:]
            if self.im:
                B = np.linalg.svd(np.stack([p, I[0]]))[2][2:]
            F.append(B)
        self.F = np.array(F)                                   # J x n x 4, tangent frames
        self.gP = qm(self.G[None], self.P[:, None])            # J x |G| x 4
        self.gF = qm(self.G[None, :, None], self.F[:, None])   # J x |G| x n x 4
        self.J = len(self.P)
        # the translates of every chart are pairwise disjoint, and the cores cover M with a margin
        ang = np.arccos(np.clip(self.G[1:, 0], -1, 1)).min()   # least displacement of a nontrivial g on S^3
        rad = np.arctan(self.a * self.n ** .5)
        self.disjoint = 2 * rad < ang or len(self.G) == 2      # for G = +-1 a gnomonic chart lies in an open half space
        y = self.rand(40000)
        self.cover = self.best(y).max()
        assert self.disjoint and self.cover < self.s0 - .2, (self.disjoint, self.cover)
        # one round moves y to y2 (sup distance at most .18 in every active chart) whenever their angle is at most self.step
        self.step = .18 * self.a / 2 / (1 + self.n * (self.a * self.s1 / 2) ** 2)
        self.N = int(np.ceil(np.pi / self.step))

    def rand(self, k):
        y = rng.normal(size=(k, 4))
        if self.im:
            y[:, 0] = 0
        return y / nrm(y)

    def greedy(self):
        """centres whose orbits of cores cover S^3: repeatedly add the worst sample point"""
        S = self.rand(6000 if len(self.G) < 50 else 30000)
        P = [np.array([1, 0, 0, 0.0])]
        d = self.cubes(S, P[0])
        while d.max() > 1.2:
            P.append(S[np.argmax(d)])
            d = np.minimum(d, self.cubes(S, P[-1]))
        return np.array(P)

    def cubes(self, y, p):
        """sup norm of y in the chart around the nearest translate of p (inf on the far side)"""
        gp = qm(self.G, p)
        k = np.argmax(y @ gp.T, 1)
        z = qm(conj(self.G[k]), y)
        B = np.linalg.svd(p[None, :])[2][1:]
        h = z @ p
        return np.where(h > 1e-9, np.abs(z @ B.T).max(1) / np.maximum(h, 1e-9) * 2 / self.a, np.inf)

    def best(self, y):
        d = np.full(len(y), np.inf)
        for j in range(self.J):
            k, x, ins = self.chart(j, y)
            d = np.minimum(d, np.where(ins, np.abs(x).max(1), np.inf))
        return d

    # --- charts and controls -------------------------------------------------------------------------------------
    def chart(self, j, y, k=None):
        """index g of the only translate that can contain y, chart coordinate, and whether y lies in g U_j"""
        h = y @ self.gP[j].T
        if k is None:
            k = np.argmax(h, 1)
        h = h[np.arange(len(y)), k]
        x = np.einsum('bnq,bq->bn', self.gF[j][k], y) / np.maximum(h, 1e-9)[:, None] * 2 / self.a
        return k, x, (h > 1e-9) & (np.abs(x).max(1) < 2)

    def unchart(self, j, k, x):
        y = self.gP[j][k] + np.einsum('bnq,bn->bq', self.gF[j][k], x) * self.a / 2
        return y / nrm(y)

    def T(self, j, k, v, y, inv=False):
        """T^j_v y, where v is the parameter of the translate g_k and the other translates have parameter zero"""
        _, x, ins = self.chart(j, y, k)
        if inv:    # exact inverse of x -> x + f(x) v:  f = min over i,sign of (1 -+ x_i/2)/(1 -+ v_i/2)
            f = np.minimum((1 - x / 2) / (1 - v / 2), (1 + x / 2) / (1 + v / 2)).min(1, keepdims=True)
            z = x - f * v
        else:
            z = x + (1 - np.abs(x).max(1, keepdims=True) / 2) * v
        return np.where(ins[:, None], self.unchart(j, k, np.where(ins[:, None], z, 0)), y)

    def P_(self, c, y, inv=False):
        for (j, k, v) in (reversed(c) if inv else c):
            act = np.abs(v).max(1) > 0
            if act.any():
                y = y.copy()
                y[act] = self.T(j, k[act], v[act], y[act], inv)
        return y

    def D(self, y, y2):
        """one round carrying y to y2 (close): continuous in (y,y2), zero on the diagonal, equivariant"""
        out = []
        for j in range(self.J):
            k, x, ins = self.chart(j, y)
            _, x2, _ = self.chart(j, y2, k)
            s = np.abs(x).max(1)
            w = np.where(ins, np.clip((self.s1 - s) / (self.s1 - self.s0), 0, 1), 0)
            v = np.where(w[:, None] > 0, w[:, None] * (x2 - x) / np.maximum(1 - s / 2, 1e-3)[:, None], 0)
            assert np.abs(v).max() < 1                         # the parameter stays in the OPEN box B
            out.append((j, k, v))
            y = np.where(w[:, None] > 0, self.T(j, k, v, y), y)
        return out, y

    def alpha(self, m, v):
        """controls carrying m along the geodesic t -> cos(t) m + sin(t) v/|v|, 0 <= t <= pi|v|"""
        r = nrm(v)
        e = np.where(r > 1e-300, v / np.maximum(r, 1e-300), 0)
        c, y, worst = [], m, 0.0
        for i in range(1, self.N + 1):
            t = np.minimum(i * np.pi / self.N, np.pi * r)
            z = np.cos(t) * m + np.sin(t) * e
            d, y = self.D(y, z)
            worst = max(worst, np.abs(y - z).max())
            c += d
        assert worst < 1e-9, worst
        self.maxparam = max(getattr(self, "maxparam", 0), max(np.abs(v).max() for _, _, v in c))
        return c

    def control(self, u):
        """the equivariant map c: S(V) -> C on the whole sphere; equals alpha on the copy of A"""
        a, b = u[:, 0].copy(), u[:, 1].copy()
        if self.im:
            a[:, 0] = 0; b[:, 0] = 0
        s = nrm(a)
        m = np.where(s > 1e-12, a / np.maximum(s, 1e-12), np.array([0, 1.0, 0, 0]))
        v = (b - (b * m).sum(1, keepdims=True) * m) / np.maximum(s, 1e-12)
        v = v / np.maximum(1, nrm(v)) * np.clip((s - .5) / (.5 ** .5 - .5), 0, 1)
        return self.alpha(m, v)

    # --- the device ------------------------------------------------------------------------------------------------
    def read(self, m, w):
        """reading of [m,w]: a representative in M of the direction, and the radius; uses only the pose"""
        r = np.sqrt((w ** 2).sum((1, 2)))
        return self.P_(self.control(w / r[:, None, None]), m), r

    def err(self, y, z):
        """distance in N = M/G between classes"""
        return np.min(np.linalg.norm(qm(self.G[None], y[:, None]) - z[:, None], axis=2), 1)

    def theta_inv(self, y, s):
        """pose with direction [y] and trivialised sphere coordinate s"""
        u = qm(y[:, None], s)
        return self.P_(self.control(u), y, inv=True), u

    def rerep(self, m, w):
        h = self.G[rng.integers(len(self.G), size=len(m))]
        return qm(h, m), qm(h[:, None], w)


def slerp(p, q, t, r=None):
    """path on a sphere from p to q through a third point (random unless given), so that antipodal ends are harmless"""
    if r is None:
        r = rng.normal(size=p.shape); r /= np.linalg.norm(r)
    t = np.asarray(t)[:, None]
    z = np.where(t < .5, (1 - 2 * t) * p + 2 * t * r, (2 - 2 * t) * r + (2 * t - 1) * q)
    return z / nrm(z)


def near_tip(X, ms, thf, rf, grid, L, k=12):
    """Lemma A on the disc A_{ms}, for the path thf(s) with radius rf(s).  Returns sample times and v as a function of s.
    The grid is bisected until, near -ms, consecutive targets differ by less than eta/4, eta = rho/L.  While the target stays
    within eta of -ms the lift passes through the boundary sphere of the disc, on which q_ms is constant, and turns there
    (three legs: out, turn, in).  Elsewhere v = log/pi, so that q_ms(v) equals the target exactly."""
    s = np.asarray(grid, float)
    for _ in range(60):
        th, rho = thf(s), rf(s)
        far = np.linalg.norm(th + ms, axis=1)                       # distance to the bad point -ms
        step = np.linalg.norm(np.diff(th, axis=0), axis=1)
        eta = np.minimum(rho[:-1], rho[1:]) / L
        bad = (step > eta / 4) & (np.minimum(far[:-1], far[1:]) < 2 * eta + 2 * step)
        if not bad.any():
            break
        s = np.sort(np.concatenate([s, (s[:-1][bad] + s[1:][bad]) / 2]))
    assert not bad.any()

    def polar(q):
        t = thf(q)
        c = np.clip(t @ ms, -1, 1)
        e = t - c[:, None] * ms
        n = nrm(e)
        return np.where(n > 1e-14, e / np.maximum(n, 1e-14), 0), np.arctan2(n[:, 0], c) / np.pi

    near = (1 - polar(s)[1]) * np.pi < rho / L
    assert not near[0] and not near[-1], "choose end points of the samples away from the bad point"
    passes, i = [], 0
    while i < len(s):
        if near[i]:
            j = i
            while near[j]:
                j += 1
            (d0, d1), (r0, r1) = polar(s[[i-1, j]])
            third = np.linalg.svd(np.stack([ms, d0] + ([np.array([1, 0, 0, 0.])] if X.im else [])))[2][-1]
            passes.append((s[i-1], s[j], r0, r1, d0, d1, third)); i = j
        i += 1
    X.passes = getattr(X, "passes", 0) + len(passes)

    def v(q):
        e, r = polar(q)
        for (sa, sb, r0, r1, d0, d1, third) in passes:
            m_ = (q > sa) & (q < sb)
            if not m_.any():
                continue
            t = 3 * (q[m_] - sa) / (sb - sa)
            r[m_] = np.where(t < 1, r0 + (1 - r0) * t, np.where(t < 2, 1, 1 + (r1 - 1) * (t - 2)))
            h = np.clip(t - 1, 0, 1)[:, None]
            if d0 @ d1 < -.9:                                       # nearly opposite: turn through a third direction
                g = np.where(h < .5, (1 - 2*h) * d0 + 2*h * third, (2 - 2*h) * third + (2*h - 1) * d1)
            else:
                g = (1 - h) * d0 + h * d1
            e[m_] = g / nrm(g)
        return e * r[:, None]
    extra = [np.linspace(sa, sb, 3 * k + 1) for (sa, sb, *_) in passes]
    return np.unique(np.concatenate([s] + extra)), v


def gaps(level):
    """components of the complement of stage `level` of the middle thirds set inside [0,1]"""
    I, g = [(0.0, 1.0)], []
    for _ in range(level):
        J = []
        for a, b in I:
            g.append((a + (b - a) / 3, a + 2 * (b - a) / 3)); J += [(a, a + (b - a) / 3), (a + 2 * (b - a) / 3, b)]
        I = J
    return sorted(g)


def direction(X, y0, bad, turns, s, spare):
    """path in M along the great circle through y0 and bad: `turns` full turns per unit of s, so it meets bad in every turn"""
    b = bad - (bad @ y0) * y0
    if np.linalg.norm(b) < 1e-6:
        b = spare - (spare @ y0) * y0
    b /= np.linalg.norm(b)
    p = 2 * np.pi * turns * s
    return np.cos(p)[:, None] * y0 + np.sin(p)[:, None] * b


def run(name, level=3, scales=6, per=40, L=100, fine=1, zooms=20, joins=600, cases=("off-off", "off-tip", "tip-off", "tip-tip", "no-zero")):
    X = Space(name)
    b0 = X.rand(1)
    X.maxparam = 0.0
    print("%s: |G|=%d, %d charts, %d rounds, dim V = 8, source dimension %d; cores cover with max coordinate %.3f < s0=%.2f"
          % (name, len(X.G), X.J, X.N, X.n + 8, X.cover, X.s0))
    # (1) identities on random data
    k = 400
    u = rng.normal(size=(k, 2, 4)); u /= np.sqrt((u ** 2).sum((1, 2)))[:, None, None]
    m = X.rand(k)
    h = X.G[rng.integers(len(X.G), size=k)]
    c1, c2 = X.control(u), X.control(qm(h[:, None], u))
    eqv = np.abs(X.P_(c2, qm(h, m)) - qm(h, X.P_(c1, m))).max()
    inv = np.abs(X.P_(c1, X.P_(c1, m), inv=True) - m).max()
    y = X.P_(c1, m)
    s = qm(conj(y)[:, None], u)
    m2, u2 = X.theta_inv(y, s)
    bij = max(np.abs(m2 - m).max(), np.abs(u2 - u).max())
    y2 = X.P_(c2, qm(h, m))
    welldef = np.abs(qm(conj(y2)[:, None], qm(h[:, None], u)) - s).max()
    onA = np.mean([np.any(np.abs(v) > 0) for _, _, v in c1])
    print("  equivariance %.1e   P^-1 P = 1 %.1e   Theta^-1 Theta = 1 %.1e   Theta well defined %.1e" % (eqv, inv, bij, welldef))
    assert max(eqv, inv, bij, welldef) < 1e-7

    # (2),(3),(4) lifts
    for ends in cases:
        t0 = -0.3 if ends.startswith("off") or ends == "no-zero" else 0.0
        t1 = 1.3 if ends.endswith("off") or ends == "no-zero" else 1.0
        # prescribed end poses
        def pose(r):
            w = rng.normal(size=(1, 2, 4)); w *= r / np.sqrt((w ** 2).sum())
            return X.rand(1), w
        p0, p1 = pose(0.3), pose(0.3)
        mA, mB = X.rand(1)[0], X.rand(1)[0]                     # references before and after J_0 (prescribed if tip ends)
        comp = gaps(level)
        J0 = comp[len(comp) // 2]
        worst = dict(read=0.0, rad=0.0, ratio=0.0)
        poses_checked = 0

        def test(M, W, y, r, ref=None):
            """evaluate the device on a pose and compare with the requested reading"""
            a, b = X.rerep(M, W)
            z, rr = X.read(a, b)
            worst["read"] = max(worst["read"], X.err(z, y).max()); worst["rad"] = max(worst["rad"], np.abs(rr - r).max())
            if ref is not None:
                worst["ratio"] = max(worst["ratio"], (np.linalg.norm(M - ref, axis=1) / r).max())
            return len(y)

        def tip_part(ref, y0, turns, dist0, length):
            """samples from distance dist0 of Z down to dist0*2^-scales, direction starting at y0 and passing -ref in every scale"""
            thf, rf = (lambda q: direction(X, y0, -ref, turns, q, b0[0])), (lambda q: dist0 * 2.0 ** -q)
            sc, vf = near_tip(X, ref, thf, rf, np.linspace(0, scales, scales * per * turns * fine + 1), L)
            T_, R_, V_ = thf(sc), rf(sc), vf(sc)
            mm = np.repeat(ref[None], len(T_), 0)
            u_ = np.stack([mm, V_], 1) / np.sqrt(1 + (V_ ** 2).sum(1))[:, None, None]
            c_ = X.control(u_)
            M_ = X.P_(c_, T_, inv=True)
            return T_, R_, M_, u_

        def join(y, r, sA, sB):
            """Theta coordinates: direction samples y, radii r, sphere coordinate from sA to sB"""
            s_ = slerp(sA.ravel(), sB.ravel(), np.linspace(0, 1, len(y))).reshape(-1, 2, 4)
            M_, u_ = X.theta_inv(y, s_)
            return M_, u_ * r[:, None, None]

        def coord(y, u_):
            return qm(conj(y)[None], u_)

        if ends == "no-zero":
            y0 = X.read(*p0)[0][0]; y1 = X.read(*p1)[0][0]
            y = slerp(y0, y1, np.linspace(0, 1, joins), X.rand(1)[0]); r = .3 + .2 * np.sin(np.linspace(0, np.pi, joins))
            r[0] = np.sqrt((p0[1] ** 2).sum()); r[-1] = np.sqrt((p1[1] ** 2).sum())
            M_, W_ = join(y, r, coord(y0, p0[1][0] / r[0]), coord(y1, p1[1][0] / r[-1]))
            poses_checked += test(M_, W_, y, r)
            e0 = np.abs(M_[0] - p0[0][0]).max() + np.abs(W_[0] - p0[1][0]).max()
            e1 = np.abs(M_[-1] - p1[0][0]).max() + np.abs(W_[-1] - p1[1][0]).max()
            assert max(e0, e1) < 1e-6
        else:
            comps = list(comp)
            if ends.startswith("off"):
                comps = [(t0, 0.0)] + comps
            if ends.endswith("off"):
                comps = comps + [(1.0, t1)]
            for (a, b) in comps:
                left = mA if a < J0[0] + 1e-12 else mB           # reference used at the left end of the gap
                right = mA if b < J0[0] + 1e-12 or b <= J0[0] else mB
                if (a, b) == J0:
                    left, right = mA, mB
                half = (b - a) / 2
                turns = 1 if half < .02 else 2
                mid = X.rand(1)[0]
                if (a, b) == (t0, 0.0) and ends.startswith("off"):
                    # prescribed off-tip start; join to the near-tip lift at reference mA by Theta
                    y0 = X.read(*p0)[0][0]
                    T_, R_, M_, u_ = tip_part(mA, y0, turns, .3, half)
                    poses_checked += test(M_, u_ * R_[:, None, None], T_, R_, mA)
                    yy = np.repeat(y0[None], joins, 0); rr = np.full(joins, .3)
                    Mj, Wj = join(yy, rr, coord(y0, p0[1][0] / .3), coord(T_[0], u_[0]))
                    poses_checked += test(Mj, Wj, yy, rr)
                    e = np.abs(Mj[0] - p0[0][0]).max() + np.abs(Wj[0] - p0[1][0]).max()
                    f = np.abs(Mj[-1] - M_[0]).max() + np.abs(Wj[-1] - u_[0] * R_[0]).max()
                    assert max(e, f) < 1e-6, (e, f)
                elif (a, b) == (1.0, t1) and ends.endswith("off"):
                    y1 = X.read(*p1)[0][0]
                    T_, R_, M_, u_ = tip_part(mB, y1, turns, .3, half)
                    poses_checked += test(M_, u_ * R_[:, None, None], T_, R_, mB)
                    yy = np.repeat(y1[None], joins, 0); rr = np.full(joins, .3)
                    Mj, Wj = join(yy, rr, coord(y1, p1[1][0] / .3), coord(T_[0], u_[0]))
                    poses_checked += test(Mj, Wj, yy, rr)
                    e = np.abs(Mj[0] - p1[0][0]).max() + np.abs(Wj[0] - p1[1][0]).max()
                    f = np.abs(Mj[-1] - M_[0]).max() + np.abs(Wj[-1] - u_[0] * R_[0]).max()
                    assert max(e, f) < 1e-6, (e, f)
                else:
                    # interior gap: near-tip lifts from the middle to both ends, joined in the middle through Theta
                    TL = tip_part(left, mid, turns, half, half)
                    TR = tip_part(right, mid, turns, half, half)
                    for (T_, R_, M_, u_), ref in ((TL, left), (TR, right)):
                        poses_checked += test(M_, u_ * R_[:, None, None], T_, R_, ref)
                    yy = np.repeat(mid[None], joins // 2, 0); rr = np.full(joins // 2, half)
                    Mj, Wj = join(yy, rr, coord(TL[0][0], TL[3][0]), coord(TR[0][0], TR[3][0]))
                    poses_checked += test(Mj, Wj, yy, rr)
                    f = np.abs(Mj[0] - TL[2][0]).max() + np.abs(Mj[-1] - TR[2][0]).max()
                    assert f < 1e-6, f
        print("  ends %-8s %6d poses  reading error %.1e  radius error %.1e  max |m-m_*|/rho %.3f"
              % (ends, poses_checked, worst["read"], worst["rad"], worst["ratio"]))
        assert worst["read"] < 1e-6 and worst["rad"] < 1e-9 and worst["ratio"] <= 1
    # (4) continuity by zooming, along joins as used above: from the coordinate of a near-tip pose to a random one
    deep, lip, first = 0.0, 0.0, 0.0
    unit = lambda q: q / np.linalg.norm(q)
    for _ in range(zooms):
        y, ms = X.rand(1)[0], X.rand(1)[0]
        co = np.clip(y @ ms, -1, 1)
        v = unit(y - co * ms) * np.arccos(co) / np.pi
        p = qm(conj(y), np.stack([ms, v]) / np.sqrt(1 + v @ v)).ravel()
        q, r = unit(rng.normal(size=8)), unit(rng.normal(size=8))
        lo, hi = 0.0, 1.0
        for z in range(6):
            t = np.linspace(lo, hi, 301)
            M_, _ = X.theta_inv(np.repeat(y[None], len(t), 0), slerp(p, q, t, r).reshape(-1, 2, 4))
            d = np.linalg.norm(np.diff(M_, axis=0), axis=1)
            i = int(d.argmax())
            first = max(first, d[i]) if z == 0 else first
            if 1e-7 < hi - lo < .1:
                lip = max(lip, d[i] * 300 / (hi - lo))
            lo, hi = t[max(i - 1, 0)], t[min(i + 2, 300)]
        deep = max(deep, d[i])
    print("  continuity of Theta^-1 along joins: largest jump %.2f at step 1/300, %.0e after zooming to length %.0e (local Lipschitz constant up to %.0f)"
          % (first, deep, hi - lo, lip))
    assert deep < 1e-6
    print("  largest control parameter used %.3f (must stay below 1)" % X.maxparam)
    assert X.maxparam < 1


def run_product(scales=4, per=16, L=150, joins=300):
    """N = RP^2 x RP^2, a five-dimensional cone.  M = S^2 x S^2, G = (Z/2)^2, V = H^2 + H^2 (i-th sign acts on the i-th H^2),
    source dimension 4+16 = 20.  A = product of two disc bundles in S(V) by (a1,a2)/sqrt 2; controls act factor by factor and
    are switched off where the i-th half of u is small, so that c is continuous on all of S(V)."""
    X = Space("RP2"); X.maxparam = 0.0
    norm = lambda u: np.sqrt((u ** 2).sum((-2, -1)))

    def control(u, i):                                            # u : k x 2 x 2 x 4
        n = norm(u[:, i])
        w = u[:, i] / np.maximum(n, 1e-12)[:, None, None]
        a, b = w[:, 0] * np.array([0, 1, 1, 1.0]), w[:, 1] * np.array([0, 1, 1, 1.0])
        s = nrm(a)
        m = np.where(s > 1e-12, a / np.maximum(s, 1e-12), np.array([0, 1.0, 0, 0]))
        v = (b - (b * m).sum(1, keepdims=True) * m) / np.maximum(s, 1e-12)
        cut = np.clip((s - .5) / (.5 ** .5 - .5), 0, 1) * np.clip((n - .4) / .2, 0, 1)[:, None]
        return X.alpha(m, v / np.maximum(1, nrm(v)) * cut)

    def read(m, w):
        r = np.sqrt((w ** 2).sum((1, 2, 3)))
        u = w / r[:, None, None, None]
        return np.stack([X.P_(control(u, i), m[:, i]) for i in (0, 1)], 1), r

    def theta_inv(y, s):
        u = qm(y[:, :, None], s)
        return np.stack([X.P_(control(u, i), y[:, i], inv=True) for i in (0, 1)], 1), u

    err = lambda y, z: np.max([X.err(y[:, i], z[:, i]).max() for i in (0, 1)])
    W = dict(read=0.0, rad=0.0, ratio=0.0, ends=0.0, n=0)

    def test(m, w, y, r, ref=None):
        h = np.sign(rng.normal(size=(len(m), 2)))                 # another representative of the same pose
        z, rr = read(m * h[:, :, None], w * h[:, :, None, None])
        W["read"] = max(W["read"], err(z, y)); W["rad"] = max(W["rad"], np.abs(rr - r).max()); W["n"] += len(m)
        if ref is not None:
            W["ratio"] = max(W["ratio"], (np.linalg.norm(m - ref, axis=2).max(1) / r).max())

    def tip(ref, y0, d0):
        rf = lambda q: d0 * 2.0 ** -q
        th = [(lambda q, i=i: direction(X, y0[i], -ref[i], i + 1, q, X.P[i])) for i in (0, 1)]
        F = [near_tip(X, ref[i], th[i], rf, np.linspace(0, scales, scales * per * (i + 1) + 1), L) for i in (0, 1)]
        sc = np.unique(np.concatenate([F[0][0], F[1][0]]))
        y = np.stack([th[i](sc) for i in (0, 1)], 1)
        u = []
        for i in (0, 1):
            v = F[i][1](sc)
            u.append(np.stack([np.repeat(ref[i][None], len(sc), 0), v], 1) / np.sqrt(2 * (1 + (v ** 2).sum(1)))[:, None, None])
        u = np.stack(u, 1)
        m = np.stack([X.P_(control(u, i), y[:, i], inv=True) for i in (0, 1)], 1)
        return y, rf(sc), m, u

    def join(y, r, s0, s1, k):
        s = slerp(s0.ravel(), s1.ravel(), np.linspace(0, 1, k)).reshape(-1, 2, 2, 4)
        m, u = theta_inv(np.repeat(y[None], k, 0), s)
        return m, u * r

    coord = lambda y, u: qm(conj(y)[:, None], u)
    refs = [X.rand(2), X.rand(2)]
    J0 = (1 / 3, 2 / 3)
    for where in ("start", "J0", "end"):                          # zero set {0} u [0,1/3] u [2/3,1] with off-tip ends outside
        if where == "J0":
            y0 = X.rand(2); h = 1 / 6
            P = [tip(R_, y0, h) for R_ in refs]
            for (y, r, m, u), R_ in zip(P, refs):
                test(m, u * r[:, None, None, None], y, r, R_)
            s0, s1, e0, e1 = coord(y0, P[0][3][0]), coord(y0, P[1][3][0]), (P[0][2][0], P[0][3][0] * h), (P[1][2][0], P[1][3][0] * h)
        else:
            h = .3; R_ = refs[0] if where == "start" else refs[1]
            m0, w0 = X.rand(2), rng.normal(size=(2, 2, 4)); w0 *= h / np.linalg.norm(w0)
            y0 = read(m0[None], w0[None])[0][0]
            y, r, m, u = tip(R_, y0, h); test(m, u * r[:, None, None, None], y, r, R_)
            s0, s1, e0, e1 = coord(y0, w0 / h), coord(y0, u[0]), (m0, w0), (m[0], u[0] * h)
        mj, wj = join(y0, h, s0, s1, joins)
        test(mj, wj, np.repeat(y0[None], joins, 0), np.full(joins, h))
        W["ends"] = max(W["ends"], np.abs(mj[0] - e0[0]).max(), np.abs(wj[0] - e0[1]).max(), np.abs(mj[-1] - e1[0]).max(), np.abs(wj[-1] - e1[1]).max())
    print("RP2xRP2 (five-dimensional cone), |G|=4, source dimension 20: %d poses  reading error %.1e  radius error %.1e  "
          "max |m-m_*|/rho %.3f  mismatch at prescribed ends and joins %.1e  passages through a bad point %d  largest parameter %.3f"
          % (W["n"], W["read"], W["rad"], W["ratio"], W["ends"], X.passes, X.maxparam))
    assert W["read"] < 1e-6 and W["rad"] < 1e-9 and W["ratio"] <= 1 and W["ends"] < 1e-6 and X.maxparam < 1


if __name__ == "__main__":
    for name in (sys.argv[1:] or ["RP2", "RP3", "L31", "Q8", "RP2xRP2"]):
        t = time.time()
        if name == "RP2xRP2":
            run_product()
            print("  %.1f s" % (time.time() - t))
            continue
        if name in ("RP2", "RP3"):
            run(name, level=3, scales=5, per=24)
        elif name == "2I":     # small charts stretch more (factors up to about 850), so Lemma A needs a tighter tolerance
            run(name, level=1, scales=3, per=6, L=5000, joins=60, zooms=1, cases=("off-off",))
        else:
            run(name, level=1, scales=4, per=16, joins=200, zooms=4, cases=("off-off", "tip-tip", "no-zero"))
        print("  %.1f s" % (time.time() - t))
