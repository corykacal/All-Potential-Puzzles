"""Negative controls for departure_review_proposition.py: the checker must fail when the construction is broken.

 1. controls c that are not equivariant (a fixed bias is added before c is computed): the identity checks must fail;
 2. trivial controls c = 0: the reading is still exact, but the pose cannot stay near m_*, so |m-m_*| <= rho must fail."""
import traceback
import numpy as np
import departure_review_proposition as R


def expect_fail(label, patch):
    R.rng = np.random.default_rng(3)
    saved = {k: getattr(R.Space, k) for k in ("control", "D", "alpha")}
    try:
        patch()
        R.run("RP2", level=1, scales=3, per=16, joins=150, zooms=2, cases=("off-tip",))
        print("NOT CAUGHT:", label)
    except AssertionError as e:
        fr = traceback.extract_tb(e.__traceback__)[-1]
        print("caught:", label, "| by line:", fr.line, "|", e)
    finally:
        for k, v in saved.items():
            setattr(R.Space, k, v)


orig = R.Space.control


def nonequiv():
    def f(self, u):
        u = u.copy(); u[:, 1] += np.array([0, .2, 0, 0]); return orig(self, u)
    R.Space.control = f


def nocontrol():
    def f(self, u):
        return orig(self, u * np.array([1, 0])[None, :, None] + 1e-12)
    R.Space.control = f


expect_fail("non-equivariant control map", nonequiv)
expect_fail("trivial control map", nocontrol)
