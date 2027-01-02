"""Checks for lab/mixed_motion.py. Run: python -B lab/test_mixed_motion.py"""
import math
import random
import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import mixed_motion as m


def turned(rng):
    """Three unit directions at right angles, from a random whole quaternion."""
    while True:
        w, x, y, z = (rng.randint(-3, 3) for _ in range(4))
        n = w * w + x * x + y * y + z * z
        if n:
            break
    rows = [(w*w + x*x - y*y - z*z, 2*(x*y - w*z), 2*(x*z + w*y)),
            (2*(x*y + w*z), w*w - x*x + y*y - z*z, 2*(y*z - w*x)),
            (2*(x*z - w*y), 2*(y*z + w*x), w*w - x*x - y*y + z*z)]
    return [tuple(rows[i][j] / n for i in range(3)) for j in range(3)]


def overlap_depth(A, B):
    """Largest distance that some point has to all faces of both blocks. Linear programming."""
    from scipy.optimize import linprog
    a, b = [], []
    for c, e, h in (A, B):
        for u, l in zip(e, h):
            for s in (1, -1):
                a.append([s * v for v in u] + [1])
                b.append(s * m.dot(u, c) + l)
    r = linprog([0, 0, 0, -1], A_ub=a, b_ub=b, bounds=[(None, None)] * 4)
    return -r.fun


def test_blocks():
    try:
        import scipy  # noqa: F401
    except ImportError:
        return print("blocks: skipped, scipy is missing")
    rng, seen = random.Random(1), [0, 0]
    for _ in range(3000):
        A = ((0, 0, 0), turned(rng), [rng.uniform(.3, 2) for _ in range(3)])
        B = (tuple(rng.uniform(-3, 3) for _ in range(3)), turned(rng), [rng.uniform(.3, 2) for _ in range(3)])
        depth = overlap_depth(A, B)
        if abs(depth) < 1e-6:
            continue
        rows = m.block_tests(A, B)
        assert len(rows) == 15 and sum(map(len, rows)) == 384
        assert m.apart(A, B) == (depth < 0), (A, B, depth)
        seen[depth < 0] += 1
    assert min(seen) > 300
    print("blocks:", seen, "pairs that overlap and that do not")


def test_one_part():
    for k in range(1, 7):
        assert m.exists(2, m.path(k)) == (k >= 2)
        assert not m.exists(3, m.path(k))
    for k in range(3, 7):
        assert m.exists(3, m.ring(k))
    for k in range(3, 6):
        assert not m.exists(4, m.ring(k))
    # the key: three sectors in the outer ring, and the inner ring for the fourth bolt
    key = [8, 8, 8, 1, 2, 4]
    assert m.serves(4, key, m.cylinder(3, 2))
    print("one part: 2 on a line, 3 on a circle, 4 for the key")


def test_torus():
    tri = m.moebius_torus()
    edges = [e for t in tri for e in combinations(t, 2)]
    assert len(set(tri)) == 14 and all(edges.count(e) == 2 for e in combinations(range(7), 2))
    for v in range(7):
        link = [set(t) - {v} for t in tri if v in t]
        near = [[j for j in range(6) if j != i and link[i] & link[j]] for i in range(6)]
        assert len(link) == 6 and all(len(n) == 2 for n in near) and m.joined(range(6), near)
    assert 7 - 21 + 14 == 0
    print("torus: seven points joined in pairs")


def test_rings():
    for n in range(1, 13):
        assert m.chinese_rings(n) == 2 ** (n + 1) // 3
    print("rings: the formula holds up to 12")


def test_numbers():
    for k in range(1, 6):
        c = m.next_number(k)
        for x, y in product(range(2 ** k), repeat=2):
            bits = [x >> i & 1 for i in range(k)] + [y >> i & 1 for i in range(k)]
            assert c.value(bits)[c.out] == (abs(x - y) == 1)
    assert all(m.parts(k) == 234 * k - 83 for k in range(2, 30))
    assert 1.8e10 < m.rooms_bound(320, 2, 4, 3) < 1.9e10
    assert 182 < math.log10(m.rooms_bound(144000, 3, 60, 30)) < 182.2
    print("numbers: the circuit is right up to 5 bits")


if __name__ == "__main__":
    for name, f in list(globals().items()):
        if name.startswith("test_"):
            f()
