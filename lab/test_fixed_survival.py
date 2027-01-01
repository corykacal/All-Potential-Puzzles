"""Fixed checks on a parabola and a finite LP for an illustrative controller."""
from fractions import Fraction as Q
import unittest

if __package__:
    from .convex_words import simplex
else:
    from convex_words import simplex


def advance(state, r):
    a, d, f, h, j = state
    return (r*a, r*r*d, f, r*h, r*r*j)


def passes(state, r):
    a, d, f, h, j = state
    return (1-r)*abs(a-d) <= f-2*h+j


# The five possible actions in the small example of survival_prior.md.
ACTIONS = [(i, tuple(Q(x, 32) for x in row)) for i, row in [
    (0, (4, 20, 4, 4)), (1, (2, 20, 6, 4)), (2, (2, 20, 6, 4)),
    (2, (3, 20, 4, 5)), (3, (3, 20, 4, 5))]]


def possible(t, u, steps):
    """Flag face before thickening. Only right sides depend on t,u."""
    # Each time includes x[0:4] and 5 mixture weights, plus final x and guess.
    size, rows = 9*steps + 5, []
    guess = size-1

    def row(entries, bound, equality=False):
        v = [0]*size
        for j, c in entries:
            v[j] += c
        rows.append((v, bound))
        if equality:
            rows.append(([-x for x in v], -bound))

    row([(guess, 1)], 1)
    # Here c=(0,0,t/2,1/2), so 4x_i + guess + p_3 = 2 + 2c_i.
    for i, c2 in enumerate((0, 0, t, 1)):
        row([(i, 4), (guess, 1)] +
            [(4+j, a[3]) for j, (_, a) in enumerate(ACTIONS)], 2+c2, True)

    for k in range(steps):
        h, q = 9*k, Q(1, 2**k)
        for sign in (-1, 1):
            row([(guess, sign*q/2)] +
                [(4+j, -sign*q*q*a[2]/2) for j, (_, a) in enumerate(ACTIONS)],
                u-2*q*t+q*q)
        row([(h+3, -2)], -1)
        row([(h+4+j, 1) for j in range(5)], 1, True)
        for i, a in ACTIONS:
            row([(h+9+i, 1)]+[(h+l, -a[l]) for l in range(4)], 0)
        if k+1 < steps:
            for i in range(4):
                row([(h+4+j, 1) for j, (state, _) in enumerate(ACTIONS) if state == i] +
                    [(h+13+j, -a[i]) for j, (_, a) in enumerate(ACTIONS)], 0, True)
    return simplex(rows, [0]*size) is not None


class TestFixed(unittest.TestCase):
    def test_exact_guard(self):
        for b in (2, 3, 7):
            r = Q(1, b)
            for n in range(1, 11):
                t = r**n
                for p in (Q(0), Q(2, 5), Q(1)):
                    good = (t*p, p, t*t, t, 1)
                    bad = (t*p + t/100, p, t*t, t, 1)
                    for k in range(n+4):
                        self.assertTrue(passes(good, r))
                        if k == n:
                            self.assertFalse(passes(bad, r))
                        good, bad = advance(good, r), advance(bad, r)

    def test_survival(self):
        for n in range(1, 5):
            t = Q(1, 2**n)
            self.assertTrue(possible(t, t*t, n+1))
            self.assertFalse(possible(t, t*t, n+2))


if __name__ == '__main__':
    unittest.main()
