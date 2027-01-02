"""Checks for research/departure/graph_sweeps_review.md. Standard library, a few seconds.

1. The pointwise estimates of Step 2 of the lifting lemma at random data.
2. The explicit one-turn motion near the tip of the shell cone: the reading is exact
   and difference quotients of the hidden pose stay bounded as the grid is refined.
Floating-point samples, not a proof.
"""
import math
import random
from unittest import TestCase, main

I = (0.0, 1.0, 0.0, 0.0)
K = (0.0, 0.0, 0.0, 1.0)
ONE = (1.0, 0.0, 0.0, 0.0)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inv(x):
    return (x[0], -x[1], -x[2], -x[3])


def unit(x):
    n = math.hypot(*x)
    return tuple(a/n for a in x)


def q(v):
    s = min(1.0, sum(a*a for a in v))
    c = 2*math.sqrt(1-s)
    return (2*s-1, c*v[0], c*v[1], c*v[2])


def hopf(x):
    return mul(mul(inv(x), I), x)


def ball_point(c, r, w):
    """The v of Step 2 for the group element c at radius r, with w the free direction."""
    mu = math.dist(c, ONE)
    if mu >= r:
        return tuple(a/mu for a in c[1:])
    return tuple(math.sqrt(1-mu*mu/4)*a for a in w)


def turn(phi, t):
    """Pose (P, V) at cone radius t. The reading is the fixed direction k."""
    c, s = math.cos(phi/2), math.sin(phi/2)
    beta = math.pi/2*(1-max(-1.0, min(1.0, 2*c/t)))
    v = (s*math.sin(beta), 0.0, -s*math.cos(beta))
    x = q(v)
    return mul(mul(x, K), inv(x)), tuple(t*a for a in v), v


class Turn(TestCase):
    def test_step_two_estimates(self):
        rng = random.Random(3)
        near = 0
        for _ in range(20000):
            a = unit(tuple(rng.gauss(0, 1) for _ in range(4)))
            size = 10**rng.uniform(-3, 1)
            b = mul(a, unit((1.0,)+tuple(size*rng.gauss(0, 1) for _ in range(3))))
            r = rng.uniform(1e-3, 1)
            w = unit(tuple(rng.gauss(0, 1) for _ in range(3)))
            c = mul(inv(a), b)
            near += math.dist(c, ONE) < r
            v = ball_point(c, r, w)
            self.assertLess(math.hypot(*v), 1+1e-9)
            x = q(v)
            self.assertLess(math.dist(x, c), 2*r+1e-6)
            P = hopf(mul(b, inv(x)))
            self.assertLess(math.dist(P, hopf(a)), 4*r+1e-6)
            self.assertLess(math.dist(mul(mul(inv(x), P), x), hopf(b)), 1e-9)
        self.assertGreater(near, 5000)

    def test_one_turn_near_the_tip(self):
        for n in (50, 100, 200, 400):
            quotient = 0.0
            rows = []
            for j in range(1, n+1):
                t = j/n
                row = [turn(2*math.pi*i/n, t) for i in range(n+1)]
                for P, V, v in row:
                    x = q(v)
                    self.assertLess(math.dist(mul(mul(inv(x), P), x), K), 1e-9)
                    self.assertLess(math.dist(P, K), 2*t+1e-9)
                    self.assertLessEqual(math.hypot(*V), t+1e-12)
                self.assertLess(math.dist(row[0][1], row[-1][1]), 1e-9)
                rows.append(row)
            for j in range(n):
                for i in range(n):
                    here = rows[j][i][0]+rows[j][i][1]
                    side = rows[j][i+1][0]+rows[j][i+1][1]
                    quotient = max(quotient, math.dist(here, side)*n/(2*math.pi))
                    if j:
                        below = rows[j-1][i][0]+rows[j-1][i][1]
                        quotient = max(quotient, math.dist(here, below)*n)
            self.assertLess(quotient, 6)


if __name__ == "__main__":
    main()
