"""Literal test of Lemma C(b) of departure_criterion.md (local continuous choice of a path inside a control fiber).

Follows the text of the proof, not the shortcut used in departure_review_proposition.py:
  z0 = (c, c', m) with P_c m = P_c' m = y; c, c' begin with rounds of dense random parameters and then carry m to y along two
  unrelated routes, so that the loop below is long;
  lambda(s) = P_{(1-s)c+sc'} m, a loop at y;
  H = a contraction of lambda with the left, top and right edges constant (stereographic coordinates about a far point);
  the square is cut into r x r small squares, each mapping into a closed cube |x| <= 1.9 of ONE chart g U_j;
  the bottom edge is pushed to the left-top-right path across one small square at a time, interpolating linearly in that chart;
  each elementary change is one round with the single nonzero parameter (new - old)/f(old).
Then the SAME extra parameters e(s) are used for nearby z = (c1, c1', m1) in Z and one last round returns to y_z.
Checked: every parameter is in the open box (-1,1); all extra parameters vanish at s = 0, 1; for z0 the extra rounds end at
the constant loop y; for z near z0 the full parameter path gamma(z,.) satisfies P_gamma(z,s) m1 = y_z for all s."""
import numpy as np
import departure_review_proposition as B


def dense(X, c, c2, s, y):
    """P_{(1-s)c+s c2} y for arrays s, y;  c, c2 have shape rounds x J x |G| x n, all entries may be nonzero"""
    for q in range(len(c)):
        for j in range(X.J):
            k = np.argmax(y @ X.gP[j].T, 1)
            y = X.T(j, k, (1 - s)[:, None] * c[q, j][k] + s[:, None] * c2[q, j][k], y)
    return y


def correct(X, c, m, via, rounds):
    """append `rounds` rounds to the parameter c which carry m on through the points `via` in turn; stays in the box"""
    y = dense(X, c, c, np.zeros(1), m[None])
    out = np.zeros((rounds,) + c.shape[1:])
    per, i = rounds // len(via), 0
    for target in via:
        p = y[0]
        a = np.arccos(np.clip(p @ target, -1, 1))
        e = target - (target @ p) * p; e = e / max(np.linalg.norm(e), 1e-300)
        for h in range(per):
            t = a * (h + 1) / per
            d, y = X.D(y, (np.cos(t) * p + np.sin(t) * e)[None])
            for (j, k, v) in d:
                out[i, j, k[0]] = v[0]
            i += 1
    return np.concatenate([c, out]), y[0]


def test(name, rng, Q0=2, amp=.45, S=2401, r=10, legs=2):
    X = B.Space(name); X.maxparam = 0
    shape = (Q0, X.J, len(X.G), X.n)
    m = X.rand(1)[0]
    c = rng.uniform(-amp, amp, shape); cc = rng.uniform(-amp, amp, shape)
    extra = legs * X.N
    # two very different routes from m to the same point y, so that the loop lambda is long
    y = X.rand(1)[0]
    w1, w2 = [list(X.rand(legs - 1)) + [y] for _ in range(2)]
    c, y1 = correct(X, c, m, w1, extra)
    cc, y2 = correct(X, cc, m, w2, extra)
    assert max(np.abs(y - y1).max(), np.abs(y - y2).max()) < 1e-9 and max(np.abs(c).max(), np.abs(cc).max()) < 1
    s = np.linspace(0, 1, S)
    lam = dense(X, c, cc, s, np.repeat(m[None], S, 0))
    # contraction in stereographic coordinates from the sample point farthest from the loop
    cand = X.rand(4000)
    p = cand[np.argmin((cand @ lam.T).max(1))]
    gap = np.degrees(np.arccos((lam @ p).max()))
    st = lambda z: (z - (z @ p)[:, None] * p) / (1 - z @ p)[:, None]
    inv = lambda x: ((((x ** 2).sum(1) - 1)[:, None] * p + 2 * x) / ((x ** 2).sum(1) + 1)[:, None])
    base = st(lam); y0 = st(y[None])

    def H(a, b):
        """homotopy at (s,t) = (a,b); a interpolated in the sampled loop"""
        pos = np.clip(a, 0, 1) * (S - 1); i = np.minimum(pos.astype(int), S - 2); f = (pos - i)[:, None]
        return inv((1 - b)[:, None] * ((1 - f) * base[i] + f * base[i + 1]) + b[:, None] * y0)

    def cube(i, l):
        """a chart (j,g) whose closed cube |x| <= 1.9 contains the image of small square (i,l)"""
        u, w = np.meshgrid(np.linspace(i / r, (i + 1) / r, 9), np.linspace(l / r, (l + 1) / r, 5))
        z = H(u.ravel(), w.ravel()); best = (9, 0, 0)
        for j in range(X.J):
            k = np.argmax(z.mean(0) @ X.gP[j].T)
            _, x, ins = X.chart(j, z, np.full(len(z), k))
            if ins.all():
                best = min(best, (np.abs(x).max(), j, k))
        return best

    # loops as lists of edges [(s0,s1), fn] ; fn(tau), tau in [0,1], gives points of M
    edge = lambda P, Q: (lambda tau: H(P[0] + (Q[0] - P[0]) * tau, P[1] + (Q[1] - P[1]) * tau))
    def evaluate(E, idx):
        out = np.empty((len(idx), 4))
        for (a, b), fn in E:
            k = (s[idx] >= a - 1e-15) & (s[idx] <= b + 1e-15)
            if k.any():
                out[k] = fn(np.clip((s[idx][k] - a) / max(b - a, 1e-300), 0, 1))
        return out

    E = [((i / r, (i + 1) / r), edge((i / r, 0), ((i + 1) / r, 0))) for i in range(r)]
    cur = evaluate(E, np.arange(S))
    assert np.abs(cur - lam).max() < 1e-9
    rounds, worst_v, worst_cube = [], 0.0, 0.0
    for l in range(r):
        E_row = E
        for i in range(r):
            mx, j, k = cube(i, l); worst_cube = max(worst_cube, mx)
            assert mx <= 1.9, "refine the subdivision"
            lo, hi = l / r, (l + 1) / r
            # position in the edge list of the bottom edge of square i (and of the descending edge before it when i > 0)
            q = i if i == 0 else i                            # top edges 0..i-1, then descending edge, then bottom edges
            old = E_row[q:q + 1] if i == 0 else E_row[q:q + 2]
            a, b = old[0][0][0], old[-1][0][1]
            mid = b - .12 * (b - a)
            new = [((a, mid), edge((i / r, hi), ((i + 1) / r, hi))), ((mid, b), edge(((i + 1) / r, hi), ((i + 1) / r, lo)))]
            E2 = E_row[:q] + new + E_row[q + len(old):]
            idx = np.where((s >= a) & (s <= b))[0]
            A_, C_ = evaluate(old, idx), evaluate(new, idx)
            assert np.abs(A_ - cur[idx]).max() < 1e-7          # the previous rounds have produced exactly lambda_a
            kk = np.full(len(idx), k)
            _, xa, ia = X.chart(j, A_, kk); _, xc, ic = X.chart(j, C_, kk)
            assert ia.all() and ic.all() and max(np.abs(xa).max(), np.abs(xc).max()) <= 1.9 + 1e-6
            fmin = 1 - max(np.abs(xa).max(), np.abs(xc).max()) / 2
            K = int(np.ceil(np.abs(xc - xa).max() / fmin / .6)) or 1
            for h in range(K):
                x0, x1 = xa + (xc - xa) * h / K, xa + (xc - xa) * (h + 1) / K
                v = (x1 - x0) / (1 - np.abs(x0).max(1, keepdims=True) / 2)
                worst_v = max(worst_v, np.abs(v).max())
                rounds.append((j, k, idx, v))
                cur[idx] = X.T(j, kk, v, cur[idx])
            E_row = E2
        E = E_row                                             # top edges of row l, then constant edges at y
    const = np.abs(cur - y).max()
    ends = max([np.abs(v[idx == 0]).max(initial=0) for _, _, idx, v in rounds] +
               [np.abs(v[idx == S - 1]).max(initial=0) for _, _, idx, v in rounds])
    print("%s: loop of length %.1f, distance %.0f deg from the contraction centre; %d squares, %d extra rounds" %
          (name, np.linalg.norm(np.diff(lam, axis=0), axis=1).sum(), gap, r * r, len(rounds)))
    print("   largest |x| in the cubes %.2f, largest extra parameter %.3f, extra parameters at s=0,1: %.0e, final loop - y: %.0e"
          % (worst_cube, worst_v, ends, const))
    assert worst_v < 1 and ends < 1e-9 and const < 1e-7

    # nearby points of Z: perturb m, c, c' and correct c' so that the triple is in Z again
    for eps in (1e-2, 1e-3, 1e-4, 1e-5):
        m1 = m + eps * X.rand(1)[0]; m1 /= np.linalg.norm(m1)
        c1, _ = correct(X, c[:Q0] + eps * rng.uniform(-1, 1, c[:Q0].shape), m1, [(z + eps * d) / np.linalg.norm(z + eps * d) for z, d in zip(w1, X.rand(legs))], extra)
        yz = dense(X, c1, c1, np.zeros(1), m1[None])[0]
        c1p, y3 = correct(X, cc[:Q0] + eps * rng.uniform(-1, 1, cc[:Q0].shape), m1,
                          [(z + eps * d) / np.linalg.norm(z + eps * d) for z, d in zip(w2[:-1], X.rand(legs))] + [yz], extra)
        assert np.abs(y3 - yz).max() < 1e-9
        mu = dense(X, c1, c1p, s, np.repeat(m1[None], S, 0))
        for (j, k, idx, v) in rounds:                         # the SAME parameters e(s) as for z0
            mu[idx] = X.T(j, np.full(len(idx), k), v, mu[idx])
        spread = np.linalg.norm(mu - y, axis=1).max()
        # last round, in one chart about y
        js = [(np.abs(X.chart(j, y[None])[1]).max() if X.chart(j, y[None])[2][0] else 9) for j in range(X.J)]
        j = int(np.argmin(js)); k = X.chart(j, y[None])[0][0]; kk = np.full(S, k)
        _, xm, im = X.chart(j, mu, kk); _, xz, iz = X.chart(j, np.repeat(yz[None], S, 0), kk)
        ok = im.all() and iz.all()
        v = (xz - xm) / (1 - np.abs(xm).max(1, keepdims=True) / 2)
        inside = ok and np.abs(v).max() < 1
        res = np.abs(X.T(j, kk, v, mu) - yz).max() if inside else np.nan
        print("   |z-z0| ~ %.0e: loop after the same e(s) stays within %.1e of y; last parameter max %.1e, at the ends %.0e; P_gamma m - y_z: %.0e%s"
              % (eps, spread, np.abs(v).max(), max(np.abs(v[0]).max(), np.abs(v[-1]).max()), res, "" if inside else "  (z too far: outside the neighbourhood)"))
        if eps <= 1e-4:
            assert inside and res < 1e-9
            assert max(np.abs(v[0]).max(), np.abs(v[-1]).max()) < 1e-9


if __name__ == "__main__":
    for name, r in (("RP2", 12), ("RP3", 12), ("L31", 14)):
        for seed in (1, 2):
            B.rng = np.random.default_rng(seed)
            test(name, np.random.default_rng(100 + seed), r=r)
