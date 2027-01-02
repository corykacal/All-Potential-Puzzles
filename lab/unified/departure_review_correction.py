"""Test of the correction lemma and of Lemma C(b) exactly as they are written in the repaired proof
(departure_criterion_section2_review.md, Part 3, Lemmas 2 and 4), with the constants stated there.

Charts come from (-3,3)^n, controls act on (-2,2)^n, the cores |x| < 1 cover M, cutoff chi = 1 up to 5/4 and 0 from 3/2 on.
 D(y,y') = one round carrying y to y'.   Checked: exact arrival, D(y,y) = 0, all parameters at most 1/4, continuity,
 and the explicit inverse  y -> y - l v,  l = min over i,+- of (2 -+ y_i)/(2 -+ v_i).
 Lemma C(b): a long loop is carried to the constant loop by p rounds e_i(s) = D(H(s,t_{i-1}), H(s,t_i)); the same e_i serve all
 nearby z, and a last round D(mu_z(s), y_z) closes up.  Every parameter of gamma is checked against 1/4."""
import numpy as np
import departure_review_proposition as B
from departure_review_lemma_c import dense


class Sp(B.Space):
    def greedy(self):
        S = self.rand(6000)
        P = [np.array([1, 0, 0, 0.0])]
        d = self.cubes(S, P[0])
        while d.max() > .9:
            P.append(S[np.argmax(d)]); d = np.minimum(d, self.cubes(S, P[-1]))
        return np.array(P)

    def __init__(self, name):
        super().__init__(name)
        if name in ("RP2", "RP3"):
            self.a = 2.02
        self.s0, self.s1 = 1.25, 1.5
        self.cover = self.best(self.rand(40000)).max()
        assert self.cover < 1, self.cover
        if name == "L31":      # the charts (-3,3)^n have disjoint translates?  the larger cube has half side 1.5 a
            self.big_ok = 2 * np.arctan(1.5 * self.a * 3 ** .5) < 2 * np.pi / 3
        else:
            self.big_ok = True  # gnomonic charts lie in open half spheres


def one(name, rng):
    X = Sp(name); X.maxparam = 0
    # the largest delta (Euclidean distance) for which the bound 1/4 holds on a large sample, found by halving
    delta = .5
    while True:
        y = X.rand(20000); y2 = y + delta * rng.uniform(0, 1, (20000, 1)) * B.nrm(y) * X.rand(20000); y2 /= B.nrm(y2)
        try:
            d, z = X.D(y, y2)
            if np.abs(z - y2).max() < 1e-12 and max(np.abs(v).max() for _, _, v in d) <= .25:
                break
        except AssertionError:
            pass
        delta /= 1.25
    d0, z0 = X.D(y, y)
    zero = max(np.abs(v).max() for _, _, v in d0)
    # continuity of D: parameters written out densely, compared at pairs a distance h apart
    def full(d):
        out = np.zeros((len(y), X.J, len(X.G), X.n))
        for (j, k, v) in d:
            out[np.arange(len(y)), j, k] = v
        return out
    cont = []
    for h in (1e-3, 1e-5, 1e-7):
        p = y + h * X.rand(len(y)); p /= B.nrm(p); q = y2 + h * X.rand(len(y)); q /= B.nrm(q)
        cont.append(np.abs(full(X.D(p, q)[0]) - full(d)).max() / h)
    # inverse formula on random cubes, including the faces
    x = rng.uniform(-2, 2, (20000, 3)); x[:2000] = np.sign(x[:2000]) * 2 * (np.abs(x[:2000]) == np.abs(x[:2000]).max(1, keepdims=True)) + x[:2000] * (np.abs(x[:2000]) < np.abs(x[:2000]).max(1, keepdims=True))
    v = rng.uniform(-1, 1, (20000, 3)); w = x + (1 - np.abs(x).max(1, keepdims=True) / 2) * v
    l = np.minimum((2 - w) / (2 - v), (2 + w) / (2 + v)).min(1, keepdims=True)
    inv = np.abs(w - l * v - x).max()
    print("%s: %d charts, cores cover (max %.3f); delta = %.4f keeps every parameter <= 1/4; D(y,y) = %.0e; local Lipschitz constants of D %s; inverse formula error %.0e"
          % (name, X.J, X.cover, delta, zero, " ".join("%.0f" % c for c in cont), inv))

    # Lemma C(b)
    S = 1201; s = np.linspace(0, 1, S)
    for trial in range(2):
        m = X.rand(1)[0]; y0 = X.rand(1)[0]
        def route(start, via):
            out, cur = [], start[None]
            for t in via:
                p = cur[0]; a = np.arccos(np.clip(p @ t, -1, 1)); e = t - (t @ p) * p; e /= max(np.linalg.norm(e), 1e-300)
                n = max(int(np.ceil(a / (.7 * delta))), 1)
                for h in range(1, n + 1):
                    d, cur = X.D(cur, (np.cos(a * h / n) * p + np.sin(a * h / n) * e)[None])
                    r = np.zeros((X.J, len(X.G), X.n))
                    for (j, k, vv) in d:
                        r[j, k[0]] = vv[0]
                    out.append(r)
            return np.array(out)
        w1, w2 = X.rand(2), X.rand(2)
        c, cc = route(m, list(w1) + [y0]), route(m, list(w2) + [y0])
        n = max(len(c), len(cc)) + 2
        pad = lambda c: np.concatenate([c, np.zeros((n - len(c),) + c.shape[1:])])
        c, cc = pad(c), pad(cc)
        assert max(np.abs(c).max(), np.abs(cc).max()) <= .25          # both lie in A_0 = [-1/4,1/4]^D0
        lam = dense(X, c, cc, s, np.repeat(m[None], S, 0))
        cand = X.rand(4000); p = cand[np.argmin((cand @ lam.T).max(1))]
        st = lambda z: (z - (z @ p)[:, None] * p) / (1 - z @ p)[:, None]
        iv = lambda q: ((((q ** 2).sum(1) - 1)[:, None] * p + 2 * q) / ((q ** 2).sum(1) + 1)[:, None])
        H = lambda t: iv((1 - t) * st(lam) + t * st(y0[None]))
        T, t = [0.0], 0.0                                              # times with consecutive loops closer than delta
        while t < 1:
            h = 1 - t
            while np.linalg.norm(H(t + h) - H(t), axis=1).max() > .9 * delta:
                h /= 1.3
            t = min(t + h, 1); T.append(t)
        cur, moves, big, ends = lam, [], 0, 0
        for a, b in zip(T, T[1:]):
            d, cur = X.D(cur, H(b)); moves.append(d)
            big = max(big, max(np.abs(v).max() for _, _, v in d)); ends = max(ends, max(max(np.abs(v[0]).max(), np.abs(v[-1]).max()) for _, _, v in d))
        arrived = np.abs(cur - y0).max()
        res = []
        for eps in (1e-3, 1e-5, 1e-7):
            m1 = m + eps * X.rand(1)[0]; m1 /= np.linalg.norm(m1)
            c1 = np.clip(c + eps * rng.uniform(-1, 1, c.shape) * (np.arange(n) < n - 2)[:, None, None, None], -.25, .25)
            yz = dense(X, c1, c1, np.zeros(1), m1[None])[0]
            c2 = np.clip(cc + eps * rng.uniform(-1, 1, c.shape) * (np.arange(n) < n - 2)[:, None, None, None], -.25, .25)
            z = dense(X, c2[:n-2], c2[:n-2], np.zeros(1), m1[None])
            if np.linalg.norm(z[0] - yz) > delta:
                res.append("eps %.0e: too far" % eps); continue
            r = np.zeros((X.J, len(X.G), X.n))
            for (j, k, vv) in X.D(z, yz[None])[0]:
                r[j, k[0]] = vv[0]
            c2[n-2] = r                                                # now P_c2 m1 = P_c1 m1 = y_z, and c1, c2 are in A_0
            mu = dense(X, c1, c2, s, np.repeat(m1[None], S, 0))
            for d in moves:
                mu = X.P_(d, mu)
            dist = np.linalg.norm(mu - yz, axis=1).max()
            if dist > delta:
                res.append("eps %.0e: loop at distance %.2f > delta" % (eps, dist)); continue
            last, out = X.D(mu, np.repeat(yz[None], S, 0))
            lb = max(np.abs(v).max() for _, _, v in last); le = max(max(np.abs(v[0]).max(), np.abs(v[-1]).max()) for _, _, v in last)
            assert lb <= .25 and np.abs(out - yz).max() < 1e-10
            res.append("eps %.0e: dist %.0e, last round max %.3f, at ends %.0e, P_gamma m - y_z %.0e" % (eps, dist, lb, le, np.abs(out - yz).max()))
        assert big <= .25 and ends < 1e-9 and arrived < 1e-9
        print("   loop length %.1f, %d rounds e_i, parameters <= %.3f, zero at the ends (%.0e), final loop - y0 %.0e" %
              (np.linalg.norm(np.diff(lam, axis=0), axis=1).sum(), len(moves), big, ends, arrived))
        for r in res:
            print("      " + r)


for name in ("RP2", "RP3", "L31"):
    B.rng = np.random.default_rng(4)
    one(name, np.random.default_rng(5))
