"""Run: python3 -B lab/test_ball_cage.py  (needs numpy, about one minute)."""
import math
import unittest
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
from ball_cage import Block, EPS, L, W, TOL, cheapest, rotation

CASES = [(2, ((1, 2), (1, 2))), (3, ((1, 3), (1, 2), (2, 3), (1, 3))), (4, ((1, 4), (2, 3), (4, 2)))]
RNG = np.random.default_rng(7)


def blocks():
    for n, edges in CASES:
        yield Block(n, edges)
        yield Block(n, edges, ball=1 + EPS / 2, tray=EPS / 2)


def legal_sample(b, count=200000):
    """Random legal centers, half of them drawn close to levels and lanes."""
    lo = np.array([-2 * EPS, -1.5, 2.5])
    hi = np.array([L + 2 * EPS, b.top + 1.5, 4 * b.n + 1.5])
    q = RNG.uniform(lo, hi, (count, 3))
    half = count // 2
    q[:half, 2] = 4 * RNG.integers(1, b.n + 1, half) + RNG.uniform(-.4, .4, half)
    q[:half // 2, 1] = 4 * RNG.integers(1, len(b.edges) + 1, half // 2) + RNG.uniform(-1.2, 1.2, half // 2)
    back = slice(half, half + half // 2)
    q[back, 1] = 4 * RNG.integers(1, len(b.edges) + 1, half // 2) + RNG.uniform(-.06, .06, half // 2)
    q[back, 0] = RNG.uniform(L - 2, hi[0], half // 2)
    return q[b.legal(q)]


class Tests(unittest.TestCase):
    def test_block_is_connected(self):
        for b in blocks():
            self.assertTrue(b.connected())

    def test_legal_moves(self):
        for b in blocks():
            q = legal_sample(b)
            self.assertGreater(len(q), 2000)
            s = RNG.random(len(q))
            level = np.clip(np.round(q[:, 2] / 4), 1, b.n) * 4
            lane = np.clip(np.round(q[:, 1] / 4), 1, len(b.edges)) * 4
            front = q[:, 0] <= L - 2
            self.assertTrue((abs(q[:, 2] - level)[front] <= b.kappa + TOL).all())
            r = q.copy(); r[:, 2] += s * (level - q[:, 2])
            self.assertTrue(b.legal(r[front]).all())
            r = q.copy(); r[:, 0] += s * (-2 * EPS - q[:, 0])
            self.assertTrue(b.legal(r[front]).all())
            deep = q[:, 0] >= 1 + EPS + b.ball
            self.assertTrue((abs(q[:, 1] - lane)[deep] <= b.a + TOL).all())
            r = q.copy(); r[:, 0] += s * (L + 2 * EPS - q[:, 0])
            self.assertTrue(b.legal(r[deep]).all())
            r = q.copy(); r[:, 1] += s * (lane - q[:, 1])
            self.assertTrue(b.legal(r[deep]).all())

    def test_sections(self):
        for b in blocks():
            xs = np.concatenate([np.linspace(-2 * EPS, 4, 160), np.linspace(L - 2, L + 2 * EPS, 90)])
            for x in xs:
                if min(abs(x - b.a), abs(x - b.kappa), abs(x - (L - 1 + b.rho))) < 1e-6:
                    continue
                if x <= 4:
                    y = np.arange(-1.3, b.top + 1.3, .0137)
                    for s in range(1, b.n + 1):
                        got = b.legal(np.stack([0*y + x, y, 0*y + 4*s], 1))
                        want = (y >= -b.a) & (y <= b.top + b.a) & (x <= b.a)
                        d = 1 + EPS - x
                        root = math.sqrt(max(0, b.ball**2 - d*d)) if d > 0 else b.ball
                        for e, ends in enumerate(b.edges, 1):
                            r = 1 + EPS if s in ends else W if min(ends) < s < max(ends) else 0
                            if r:
                                want |= abs(y - 4*e) <= r - root
                        edge = np.zeros(len(y), bool)
                        edge[1:] |= want[1:] != want[:-1]; edge[:-1] |= want[1:] != want[:-1]
                        self.assertTrue((got == want)[~edge].all())
                else:
                    z = np.arange(2.6, 4*b.n + 1.4, .0137)
                    for e, ends in enumerate(b.edges, 1):
                        i, j = sorted(ends)
                        d = max(0, x - L + 1)
                        root = math.sqrt(max(0, b.rho**2 - d*d))
                        inside = (z >= 4*i - b.a) & (z <= 4*j + b.a)
                        want = inside if d >= b.rho else inside & (
                            (z <= 4*i + 1 + EPS - root) | (z >= 4*j - 1 - EPS + root))
                        got = b.legal(np.stack([0*z + x, 0*z + 4*e, z], 1))
                        edge = np.zeros(len(z), bool)
                        edge[1:] |= want[1:] != want[:-1]; edge[:-1] |= want[1:] != want[:-1]
                        self.assertTrue((got == want)[~edge].all())

    def test_tilting_needs_room(self):
        """Extents of a cube turned about an inner point grow with the angle."""
        n = RNG.normal(size=(20000, 3)); n /= np.linalg.norm(n, axis=1)[:, None]
        D = 1.0
        q = RNG.normal(size=(20000, 3)); q *= (RNG.random(20000) * D / np.linalg.norm(q, axis=1))[:, None]
        last = None
        for t in np.linspace(0, .25, 60):
            U = rotation(n * t)
            g = abs(U).sum(2)
            shift = np.einsum("nij,nj->ni", U, q)
            now = np.stack([200*D*g - shift, 200*D*g + shift])
            if last is not None:
                self.assertTrue((now - last > -1e-9).all())
            last = now
            self.assertTrue((g.max(1) - 1 >= .49 * t - 1e-12).all())

    def test_stem_never_touches(self):
        for b in blocks():
            D = 4 * (b.n + len(b.edges)) + 40
            q = legal_sample(b, 100000)
            angle = 2*D/(200*D) + 2*D/(400*D)
            w = RNG.normal(size=q.shape); w *= (angle / np.linalg.norm(w, axis=1))[:, None]
            U = rotation(w)
            for _ in range(20):
                t = RNG.uniform(.9, 20, len(q))
                a = RNG.uniform(0, 2*np.pi, len(q))
                p = q + np.einsum("nij,nj->ni", U, np.stack([-t, .25*np.cos(a), .25*np.sin(a)], 1))
                p = p[p[:, 0] > -2]
                # The sup margin inside one hole; ends in x are overlaps of holes.
                p[:, 0] = np.where(p[:, 0] < -1.5, -1.5, p[:, 0])
                self.assertGreater(b.clearance_in_holes(p).min(), 0)

    def test_cheapest_prices(self):
        b = Block(2, ((1, 2), (1, 2)))
        seat = {1: (0, 60, 80), 2: (0, 60, 160)}
        # Lane 2 run from state 2 to state 1 counts +1, the other way -1.
        for goal, turns, d in ((1, 0, 0), (2, 0, 1), (2, -1, 1), (1, 1, 2), (1, -1, 2), (2, 1, 3)):
            got = cheapest(b, seat[1], seat[goal], turns, b.price(d) + 3)
            self.assertAlmostEqual(got, b.price(d), places=7)


if __name__ == "__main__":
    unittest.main()
