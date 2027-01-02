"""Numerical checks for research/departure/parameter_rule.md. Needs numpy. About one second.
They test formulas on samples and prove no topological step."""
import numpy as np

rng = np.random.default_rng(5)


def skew(k):
    a = rng.normal(size=(k, k))
    return a - a.T


def psi(x):
    """1 + 2 x^2 + 2 x sqrt(1 + x^2) for a skew matrix of operator norm at most one."""
    k = len(x)
    w, v = np.linalg.eigh(np.eye(k) + x @ x)
    root = v @ np.diag(np.sqrt(np.clip(w, 0, None))) @ v.T
    return np.eye(k) + 2 * x @ x + 2 * x @ root


def unit(k):
    v = rng.normal(size=k)
    return v / np.linalg.norm(v)


def test_psi():
    for k in (4, 5, 6):
        for norm in (0.3, 0.9, 1.0):
            x = skew(k)
            x *= norm / np.linalg.norm(x, 2)
            r = psi(x)
            assert np.allclose(r @ r.T, np.eye(k), atol=1e-7)
            assert np.linalg.det(r) > 0
            th = np.sort(np.abs(np.linalg.eigvals(x).imag))
            angles = np.sort(np.abs(np.angle(np.linalg.eigvals(r))))
            assert np.allclose(angles, 2 * np.arcsin(np.clip(th, 0, 1)), atol=1e-5)


def test_one_letter():
    """Cayley rotations with R z = y are the solutions of A w = (y-z)/2, w = (y+z)/2."""
    for k in (4, 5, 6):
        for _ in range(20):
            z, y = unit(k), unit(k)
            w, b = (y + z) / 2, (y - z) / 2
            assert abs(w @ b) < 1e-12
            n2 = w @ w
            base = (np.outer(b, w) - np.outer(w, b)) / n2
            p = np.eye(k) - np.outer(w, w) / n2
            a = base + p @ skew(k) @ p
            assert np.allclose(a @ w, b)
            r = (np.eye(k) + a) @ np.linalg.inv(np.eye(k) - a)
            assert np.allclose(r @ z, y)


def test_clip():
    for _ in range(2000):
        eps = rng.uniform(0.001, 0.5)
        c1 = rng.normal(size=4)
        c1 *= rng.uniform(0, 1) / np.abs(c1).max()
        c = c1 / max(1 - eps, np.abs(c1).max())
        assert np.abs(c).max() <= 1 + 1e-12
        assert np.abs(c - c1).max() <= eps + 1e-12
        c0 = c1 * rng.uniform(0, 1) ** 0.1
        s = (1 - eps) * c0
        assert np.allclose(s / max(1 - eps, np.abs(s).max()), c0)


def test_spheres():
    lo, hi = 1 - 1 / 4 - 1 / 32, 1 + 1 / 4 + 1 / 32
    assert lo > 0 and hi / 2 < lo


def chain_ranks(q, n, opposite):
    """Degrees of the homology of the chain space Z_q(m,y). opposite says y = -m.
    y = m is the flag None, a general y is False."""
    if q == 1:
        return [] if opposite is True else [0]
    flip = {True: None, None: True, False: False}[opposite]
    return [0] + [d + n - 1 for d in chain_ranks(q - 1, n, flip)]


def test_ranks():
    for n in range(3, 9):
        for flag in (True, None, False):
            d = chain_ranks(4, n, flag)
            assert d[:3] == [0, n - 1, 2 * n - 2]
            assert n not in d and [x for x in d if x < n] == [0, n - 1]


def test_dimension():
    for n in range(3, 12):
        sphere = (1 + 4 * (n * (n + 1) // 2) + 1) + (n + 1) - 1
        assert sphere == 2 * n * n + 3 * n + 2
        assert n + sphere == 2 * (n + 1) ** 2
    m = 32
    assert 3 * m - 1 + -(-m * (m + 1) // 6) == 271


if __name__ == "__main__":
    for name, f in list(globals().items()):
        if name.startswith("test_"):
            f()
            print("ok", name)
