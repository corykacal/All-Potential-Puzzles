"""Independent numerical test of Theorem 1 of departure_criterion.md, in a closed form that fits the exit model literally.

Theorem 1 is stated for the OPEN cone on L = S^2 x S^2, which is not a finite complex.  For the closed cone CL use
    X = SO(3)^2 x S^6,  S^6 = {(w,v) in R^5 x R^2 : |w|^2+|v|^2 = 1},   R(a,w,v) = [a q(w/|w|), |w|].
The extra v = sqrt(1-|w|^2) e(t), e a path in the circle, handles all visits to radius one with both ends prescribed.
q : S^4 -> L is the semialgebraic map  u -> first four coordinates in D^4 = D^2 x D^2 -> S^2 x S^2,
D^2 -> S^2, z -> (2 sqrt(1-|z|^2) z, 1-2|z|^2), which collapses the boundary circle to the south pole.
The reading is evaluated from (a,w,v) alone.  Path: zero set = Cantor stage, directions through the bad point of BOTH factors
in every dyadic scale on both sides of every gap, off-tip ends prescribed at random (half of them in the lower half of S^4)."""
import numpy as np

rng = np.random.default_rng(7)
S = np.array([0, 0, -1.0])
nz = lambda a: np.linalg.norm(a, axis=-1, keepdims=True)
unit = lambda a: a / nz(a)


def q2(z):
    r2 = np.minimum((z ** 2).sum(-1, keepdims=True), 1)
    return np.concatenate([2 * np.sqrt(1 - r2) * z, 1 - 2 * r2], -1)


def split(u):
    """S^4 -> D^4 -> D^2 x D^2 (radial rescaling between the Euclidean norm and the larger of the two norms)"""
    y = u[..., :4]
    m = np.maximum(nz(y[..., :2]), nz(y[..., 2:]))
    z = np.where(m > 1e-300, y * nz(y) / np.maximum(m, 1e-300), 0)
    return z[..., :2], z[..., 2:]


def unsplit(z1, z2, sign=1.0):
    z = np.concatenate([z1, z2], -1)
    m = np.maximum(nz(z1), nz(z2))
    y = np.where(m > 1e-300, z * m / np.maximum(nz(z), 1e-300), 0)
    return np.concatenate([y, sign * np.sqrt(np.maximum(1 - (y ** 2).sum(-1, keepdims=True), 0))], -1)


def read(a, w):
    """direction and radius of a pose; a has shape k x 2 x 3 x 3"""
    r = nz(w)
    z1, z2 = split(w / r)
    return np.stack([np.einsum('kij,kj->ki', a[:, 0], q2(z1)), np.einsum('kij,kj->ki', a[:, 1], q2(z2))], 1), r[:, 0]


def rot(x, y):
    """minimal rotation taking x to y (not antipodal)"""
    v = np.cross(x, y); c = (x * y).sum(-1)[..., None, None]
    K = np.zeros(x.shape[:-1] + (3, 3))
    K[..., 0, 1], K[..., 0, 2], K[..., 1, 2] = -v[..., 2], v[..., 1], -v[..., 0]
    K = K - np.swapaxes(K, -1, -2)
    return np.eye(3) + K + K @ K / (1 + c)


def rand_rot():
    Q, R = np.linalg.qr(rng.normal(size=(3, 3)))
    Q = Q * np.sign(np.diag(R))
    return Q * np.sign(np.linalg.det(Q))


def factor(A, thf, rf, grid, L=8, k=10):
    """Lemma A for one factor D^2 -> S^2 and the map A q2.  Returns sample times and an exact function z(s) with
    |A q2(z(s)) - th(s)| of order rho(s)/L: the inverse of A q2 away from the bad point A S, and a passage through the boundary
    circle (out, turn, in), where A q2 is constant, while the target is within rho/L of the bad point."""
    s = np.asarray(grid, float)
    bad = A @ S
    while True:
        th, r = thf(s), rf(s)
        far, step = nz(th - bad)[:, 0], nz(np.diff(th, axis=0))[:, 0]
        eta = np.minimum(r[1:], r[:-1]) / L
        b = (step > eta / 4) & (np.minimum(far[1:], far[:-1]) < 2 * eta + 2 * step)
        if not b.any():
            break
        s = np.sort(np.concatenate([s, (s[1:][b] + s[:-1][b]) / 2]))

    def polar(q):
        x = thf(q) @ A                                          # A^T th
        return np.sqrt((1 - np.clip(x[:, 2], -1, 1)) / 2), np.arctan2(x[:, 1], x[:, 0])

    near, passes, i = far < r / L, [], 0
    assert not near[0] and not near[-1]
    while i < len(s):
        if near[i]:
            j = i
            while near[j]:
                j += 1
            (R0, R1), (a0, a1) = polar(s[[i-1, j]])
            passes.append((s[i-1], s[j], R0, R1, a0, (a1 - a0 + np.pi) % (2 * np.pi) - np.pi)); i = j
        i += 1

    def z(q):
        R, a = polar(q)
        for (sa, sb, R0, R1, a0, d) in passes:
            k_ = (q > sa) & (q < sb); t = 3 * (q[k_] - sa) / (sb - sa)
            R[k_] = np.where(t < 1, R0 + (1 - R0) * t, np.where(t < 2, 1, 1 + (R1 - 1) * (t - 2)))
            a[k_] = a0 + d * np.clip(t - 1, 0, 1)
        return R[:, None] * np.stack([np.cos(a), np.sin(a)], 1)
    extra = [np.linspace(sa, sb, 3 * k + 1) for (sa, sb, *_) in passes]
    W["passes"] = W.get("passes", 0) + len(passes)
    return np.unique(np.concatenate([s] + extra)), z


def near_tip(A, y0, turns, dist0, scales=6, per=30):
    """lift with reference A = (A1,A2), radius dist0 2^-s, directions = great circles from y0[i] through the bad point A_i S"""
    thf = []
    for i in range(2):
        b = A[i] @ S - ((A[i] @ S) @ y0[i]) * y0[i]; b = b / nz(b)
        thf.append(lambda s, i=i, b=b: np.cos(2*np.pi*turns[i]*s)[:, None] * y0[i] + np.sin(2*np.pi*turns[i]*s)[:, None] * b)
    rf = lambda s: dist0 * 2.0 ** -s
    F = [factor(A[i], thf[i], rf, np.linspace(0, scales, scales * per * turns[i] + 1)) for i in range(2)]
    s = np.unique(np.concatenate([F[0][0], F[1][0]]))
    z = [F[i][1](s) for i in range(2)]
    th = np.stack([thf[i](s) for i in range(2)], 1); r = rf(s)
    a = np.stack([rot(q2(z[i]) @ A[i].T, th[:, i]) @ A[i] for i in range(2)], 1)
    return th, r, a, unsplit(z[0], z[1])


def join(th, r, a0, u0, a1, u1):
    """step (i) of the proof: any path u in S^4 from u0 to u1, then a(t) with a q(u) = th and prescribed ends"""
    k = len(r); t = np.linspace(0, 1, k)[:, None]
    mid = unit(rng.normal(size=5))
    u = unit(np.where(t < .5, (1-2*t)*u0 + 2*t*mid, (2-2*t)*mid + (2*t-1)*u1))
    z = split(u); a = np.empty((k, 2, 3, 3))
    for i in range(2):
        x = q2(z[i]); B, C = np.empty((k, 3, 3)), np.empty((k, 3, 3))
        B[0], C[0] = frame(x[0]), frame(th[0, i])
        rb, rc = rot(x[:-1], x[1:]), rot(th[:-1, i], th[1:, i])
        for h in range(k - 1):
            B[h+1], C[h+1] = rb[h] @ B[h], rc[h] @ C[h]
        g0, g1 = C[0].T @ a0[i] @ B[0], C[-1].T @ a1[i] @ B[-1]   # both fix e3: rotations about the axis (connected fiber)
        f0, f1 = np.arctan2(g0[1, 0], g0[0, 0]), np.arctan2(g1[1, 0], g1[0, 0])
        f = f0 + (f1 - f0) * t[:, 0]
        Rz = np.zeros((k, 3, 3)); Rz[:, 0, 0] = Rz[:, 1, 1] = np.cos(f); Rz[:, 1, 0] = np.sin(f); Rz[:, 0, 1] = -np.sin(f); Rz[:, 2, 2] = 1
        a[:, i] = C @ Rz @ np.swapaxes(B, 1, 2)
    return a, u


def frame(x):
    Q = np.linalg.svd(x[None, :])[2]
    F = np.stack([Q[1], Q[2], x], 1)
    return F * np.array([np.sign(np.linalg.det(F)), 1, 1])


def gaps(level):
    I, g = [(0.0, 1.0)], []
    for _ in range(level):
        J = []
        for a, b in I:
            d = (b - a) / 3; g.append((a + d, a + 2*d)); J += [(a, a + d), (a + 2*d, b)]
        I = J
    return sorted(g)


W = dict(read=0.0, rad=0.0, ratio=0.0, ends=0.0, n=0)


def check(a, u, th, r, ref=None):
    y, rr = read(a, u * r[:, None])
    W["read"] = max(W["read"], np.abs(y - th).max()); W["rad"] = max(W["rad"], np.abs(rr - r).max()); W["n"] += len(r)
    W["orth"] = max(W.get("orth", 0), np.abs(np.swapaxes(a, 2, 3) @ a - np.eye(3)).max())
    if ref is not None:
        W["ratio"] = max(W["ratio"], (np.linalg.norm(a - ref, axis=(2, 3)).max(1) / r).max())


for trial in range(4):
    A0, A1 = np.stack([rand_rot(), rand_rot()]), np.stack([rand_rot(), rand_rot()])
    g = gaps(3); J0 = g[3]
    pieces = [("start", .3)] + [(J, (J[1] - J[0]) / 2) for J in g] + [("end", .3)]
    for J, h in pieces:
        if J in ("start", "end"):
            # prescribed off-tip pose; trial parity puts it in the lower half of S^4, outside the half used near the tip
            a_, u_ = np.stack([rand_rot(), rand_rot()]), unit(rng.normal(size=5))
            u_[4] = -abs(u_[4]) if trial % 2 else abs(u_[4])
            y0 = read(a_[None], u_[None] * h)[0][0]; ref = A0 if J == "start" else A1
            th, r, a, u = near_tip(ref, y0, (1, 2), h); check(a, u, th, r, ref)
            k = 800; tt = np.repeat(y0[None], k, 0)
            # the radius goes up to one and back while joining: visits to the base of the closed cone
            rr = h + (1 - h) * np.sin(np.linspace(0, np.pi, k)) ** 2
            aj, uj = join(tt, rr, a_, u_, a[0], u[0]); check(aj, uj, tt, rr)
            v = np.sqrt(np.maximum(1 - rr ** 2, 0))[:, None] * np.stack([np.cos(np.linspace(0, 2, k)), np.sin(np.linspace(0, 2, k))], 1)
            assert np.abs((uj * rr[:, None]) ** 2).sum(1).max() <= 1 + 1e-12 and np.abs((rr ** 2 + (v ** 2).sum(1)) - 1).max() < 1e-12
            W["ends"] = max(W["ends"], np.abs(aj[0] - a_).max(), np.abs(uj[0] - u_).max(), np.abs(aj[-1] - a[0]).max(), np.abs(uj[-1] - u[0]).max())
        else:
            left, right = (A0, A1) if J == J0 else ((A0, A0) if J[1] <= J0[0] else (A1, A1))
            y0 = np.stack([unit(rng.normal(size=3)) for _ in range(2)])
            P = [near_tip(R_, y0, (1, 2), h) for R_ in (left, right)]
            for (th, r, a, u), R_ in zip(P, (left, right)):
                check(a, u, th, r, R_)
            k = 300; tt = np.repeat(y0[None], k, 0); rr = np.full(k, h)
            aj, uj = join(tt, rr, P[0][2][0], P[0][3][0], P[1][2][0], P[1][3][0]); check(aj, uj, tt, rr)
            W["ends"] = max(W["ends"], np.abs(aj[0] - P[0][2][0]).max(), np.abs(aj[-1] - P[1][2][0]).max())
print("poses tested %d, passages of a direction through its bad point %d; reading error %.1e; radius error %.1e; orthogonality error %.1e; max |a-a_*|/rho near the tip %.3f; "
      "mismatch at prescribed ends and joins %.1e" % (W["n"], W["passes"], W["read"], W["rad"], W["orth"], W["ratio"], W["ends"]))
assert W["read"] < 1e-6 and W["rad"] < 1e-12 and W["ratio"] <= 1 and W["ends"] < 1e-6
print("OK: closed cone on S^2 x S^2 with source SO(3)^2 x S^6 (dimension 12), both ends, Cantor stage zero set")
