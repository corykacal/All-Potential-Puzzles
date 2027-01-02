"""Numerical illustration of the tip lift in research/departure/four_sphere_bypass.md.

The link is the boundary of the 5-simplex, carried to the round four-sphere in
R^5 by central projection.  The stable identification is the identity here, so
this tests the push, the perturbation off the 2-skeleton and the correction.
It proves nothing about other homotopy spheres.  Needs numpy, about 1 second.
"""
import numpy as np

E = np.eye(6) - 1 / 6
BASIS = np.linalg.svd(E)[2][:5]          # orthonormal basis of the sum-zero plane


def surface(y):
    """Point of the boundary of the simplex on the ray of y from the centre."""
    y = y - y.min()
    return y / y.sum()


def split(x):
    """x = (1-s) a + s b, a in the 2-skeleton, b in the dual graph; s and both parts."""
    order = np.argsort(-x, kind="stable")
    lam = np.append(x[order], 0.0)
    low, high = np.zeros(6), np.zeros(6)
    for k in range(1, 6):
        part = np.zeros(6)
        part[order[:k]] = lam[k - 1] - lam[k]
        if k <= 3:
            low += part
        else:
            high += part
    return high.sum(), low, high


def with_s(x, new):
    s, low, high = split(x)
    if s in (0.0, 1.0):
        return x
    t = new(s)
    return low * (1 - t) / (1 - s) + high * t / s


def push(r, x):
    """The homeomorphism psi_r: the level s = 1/2 goes to 1/(2r)."""
    c = 1 / (2 * r)
    return with_s(x, lambda s: 2 * s * c if s <= .5 else c + (2 * s - 1) * (1 - c))


def unlimit(y):
    """Inverse of the limit map on A = {s >= 1/2}, defined off the 2-skeleton."""
    return with_s(y, lambda s: (1 + s) / 2)


def to_round(x):
    v = BASIS @ (x - 1 / 6)
    return v / np.linalg.norm(v)


def steer(c, p):
    return (p + c) / np.linalg.norm(p + c)


def correct(c, p, y):
    """Control near c taking p exactly to y."""
    return np.linalg.norm(p + c) * y - p


def request(nodes, t):
    """Infinitely fast tour as t tends to 0: node j is reached at time 2^-j."""
    j = int(np.floor(-np.log2(t)))
    lo, hi = 2.0 ** (-j - 1), 2.0 ** (-j)
    a = (t - lo) / (hi - lo)
    return surface((1 - a) * nodes[j + 1] + a * nodes[j])


def run(seed=0, depth=36, per=40, w0=.4, size=.15):
    rng = np.random.default_rng(seed)
    nodes = []
    for j in range(depth + 2):           # mostly points of the 2-skeleton
        k = int(rng.integers(1, 5))
        x = np.zeros(6)
        x[rng.permutation(6)[:k]] = rng.dirichlet(np.ones(k))
        nodes.append(x)
    shifted = [x + 2.0 ** -j * .05 * rng.normal(size=6) for j, x in enumerate(nodes)]
    c0 = rng.normal(size=5)
    c0 *= size / np.linalg.norm(c0)
    rows = []
    for t in np.exp(np.linspace(np.log(2.0 ** -depth), np.log(.3), depth * per)):
        want = to_round(request(nodes, t))
        # the perturbed request, then pulled back by the reference control
        target = request(shifted, t)
        p = to_round(target)
        # solve steer(c0, z) = p for z on the sphere
        b = -p @ c0
        z = p * (-b + np.sqrt(b * b + 1 - c0 @ c0)) - c0
        pulled = surface(BASIS.T @ z)
        u = unlimit(pulled)
        q = to_round(push(w0 / t if w0 > t else 1.0, u))
        c = correct(c0, q, want)
        rows.append((t, split(u)[0], np.linalg.norm(c - c0),
                     np.linalg.norm(steer(c, q) - want)))
    return np.array(rows)


if __name__ == "__main__":
    for seed in range(5):
        r = run(seed)
        small = r[r[:, 0] < .05]
        print(f"seed {seed}: error {r[:, 3].max():.1e}, least s {r[:, 1].min():.3f}, "
              f"largest correction/t {(small[:, 2] / small[:, 0]).max():.2f}, "
              f"last correction {r[0, 2]:.1e}")
