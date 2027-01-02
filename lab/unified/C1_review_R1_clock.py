"""Referee R1. Numerical test of steps A1 and A2 of the addendum in REVIEW_R1.md (budget clock).

For a fixed path the chains (c_0,...,c_r), c_i=(t_i,h^i), t_i+sum_j h^i_j = s_i = i*Lambda/r, t and h nondecreasing,
h^i-h^{i-1} >= V(gamma|[t_{i-1},t_i]) become, in the coordinates psi_i = t_i+sum_j v_j(t_i), k^i = h^i-v(t_i), the convex
polytope {psi, k nondecreasing, psi_0=0, k^0=0, psi_r=psi(1), k^r=b-v(1), psi_i+sum_j k^i_j=s_i}.
Checks, exactly in rationals, for random nondecreasing piecewise linear v (flat pieces and steep pieces included):
 1. random points of the polytope give chains satisfying every original constraint, and conversely (round trip);
 2. midpoints in the new coordinates are again legal; midpoints in the OLD coordinates (t,h) can be illegal;
 3. along the interpolated clock: v(t(s)) <= h(s)+Lambda/r and v(1)-v(t(s)) <= b-h(s)+Lambda/r;
 4. two paths with the same (position,budget) at clocks s, s' splice at total cost <= b+2*Lambda/r.
Run: python3 -I C1_review_R1_clock.py
"""
import random
from fractions import Fraction as Fr

random.seed(3)
m = 2


def rnd(n=12):
    return Fr(random.randint(0, n), n)


class PL:
    """nondecreasing PL v:[0,1]->R^m with v(0)=0, and psi(t)=t+sum v_j(t)"""
    def __init__(self):
        k = random.randint(2, 7)
        self.t = sorted({Fr(0), Fr(1)} | {Fr(random.randint(1, 59), 60) for _ in range(k)})
        self.v = [(Fr(0),) * m]
        for _ in self.t[1:]:
            self.v.append(tuple(a + random.choice((Fr(0), Fr(0), Fr(1, 50), rnd())) for a in self.v[-1]))
        self.psi = [t + sum(v) for t, v in zip(self.t, self.v)]

    def at(self, x, xs, ys):
        for a, b, p, q in zip(xs, xs[1:], ys, ys[1:]):
            if a <= x <= b:
                w = (x - a) / (b - a)
                return tuple((1 - w) * c + w * d for c, d in zip(p, q))
        raise ValueError

    def val(self, t):
        return self.at(t, self.t, self.v)

    def inv_psi(self, x):
        return self.at(x, self.psi, [(t,) for t in self.t])[0]


def random_polytope_point(p, b, r, s):
    """walk: a random nondecreasing (psi,k) from 0 to (psi(1), b-v(1)) with prescribed l1 norm at each step"""
    end = [p.psi[-1]] + [bj - vj for bj, vj in zip(b, p.v[-1])]
    cur, out = [Fr(0)] * (m + 1), [tuple([Fr(0)] * (m + 1))]
    for i in range(1, r + 1):
        need = s[i] - s[i - 1]
        order = random.sample(range(m + 1), m + 1)
        left = [e - c for e, c in zip(end, cur)]
        inc = [Fr(0)] * (m + 1)
        for q in order:                       # random greedy split, then top up
            inc[q] = min(left[q], need) * rnd()
            need -= inc[q]
        for q in order:
            x = min(left[q] - inc[q], need)
            inc[q] += x
            need -= x
        assert need == 0
        cur = [c + x for c, x in zip(cur, inc)]
        out.append(tuple(cur))
    return out


def to_chain(p, pt):
    out = []
    for x in pt:
        t = p.inv_psi(x[0])
        out.append((t,) + tuple(k + v for k, v in zip(x[1:], p.val(t))))
    return out


def legal(p, b, s, ch):
    if ch[0] != (0,) * (m + 1) or ch[-1] != (1,) + tuple(b):
        return False
    for i, c in enumerate(ch):
        if sum(c) != s[i] or not 0 <= c[0] <= 1 or any(not 0 <= h <= bj for h, bj in zip(c[1:], b)):
            return False
        if i:
            a = ch[i - 1]
            if a[0] > c[0]:
                return False
            va, vc = p.val(a[0]), p.val(c[0])
            if any(c[1 + j] - a[1 + j] < vc[j] - va[j] for j in range(m)):
                return False
    return True


old_mid_bad = trials = worst = 0
for _ in range(1500):
    p = PL()
    b = [v + random.choice((Fr(0), Fr(1, 7), rnd())) for v in p.v[-1]]
    Lam, r = 1 + sum(b), random.choice((2, 3, 5, 8))
    s = [i * Lam / r for i in range(r + 1)]
    x, y = (random_polytope_point(p, b, r, s) for _ in range(2))
    cx, cy = to_chain(p, x), to_chain(p, y)
    assert legal(p, b, s, cx) and legal(p, b, s, cy)                                   # 1
    back = [(c[0] + sum(p.val(c[0])),) + tuple(h - v for h, v in zip(c[1:], p.val(c[0]))) for c in cx]
    assert back == x
    mid = [tuple((a + c) / 2 for a, c in zip(u, w)) for u, w in zip(x, y)]
    assert legal(p, b, s, to_chain(p, mid))                                            # 2
    old_mid_bad += not legal(p, b, s, [tuple((a + c) / 2 for a, c in zip(u, w)) for u, w in zip(cx, cy)])
    trials += 1
    for _ in range(4):                                                                 # 3
        i, w = random.randrange(r), rnd()
        c = tuple((1 - w) * a + w * e for a, e in zip(cx[i], cx[i + 1]))
        v = p.val(c[0])
        for j in range(m):
            assert v[j] <= c[1 + j] + Lam / r and p.v[-1][j] - v[j] <= b[j] - c[1 + j] + Lam / r
            worst = max(worst, (v[j] - c[1 + j]) / (Lam / r))
print(f"1-3 passed on {trials} random paths; midpoints illegal in the old coordinates: {old_mid_bad};"
      f" largest overdraft used: {float(worst):.2f} of Lambda/r")
print("4 follows from 3 by adding the two bounds at equal h: cost <= h+Lambda/r + b-h+Lambda/r.")
