"""Checks for four_sphere_bypass.md. Needs numpy, about 1 second."""
from itertools import combinations
from unittest import TestCase, main
import numpy as np
from tip_push import push, run, split, unlimit


class TipPush(TestCase):
    def test_push_matches_its_limit(self):
        rng = np.random.default_rng(1)
        for _ in range(300):
            x = np.zeros(6)
            x[rng.permutation(6)[:5]] = rng.dirichlet(np.ones(5))
            s = split(x)[0]
            lam = np.sort(x)[::-1]
            self.assertAlmostEqual(s, 4 * lam[3] + lam[4])
            u = unlimit(x)
            self.assertGreaterEqual(split(u)[0], .5)
            for r in (1, 3, 50, 1e4):
                self.assertLessEqual(np.abs(push(r, u) - x).max(), 1 / r)
            np.testing.assert_allclose(push(1, x), x, atol=1e-12)

    def test_zero_level_is_the_two_skeleton(self):
        for k in range(1, 6):
            for face in combinations(range(6), k):
                x = np.zeros(6)
                x[list(face)] = 1 / k
                self.assertEqual(split(x)[0] < 1e-12, k <= 3)

    def test_lift_is_exact_and_control_converges(self):
        for seed in range(8):
            r = run(seed)
            self.assertLess(r[:, 3].max(), 1e-12)
            small = r[r[:, 0] < .05]
            self.assertLess((small[:, 2] / small[:, 0]).max(), 2)


if __name__ == "__main__":
    main()
