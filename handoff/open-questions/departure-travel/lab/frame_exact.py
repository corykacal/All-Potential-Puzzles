"""Inequalities behind the exact globe factor in research/travel/frame_exact.md.

Every bound uses monotone cells, so the grid adds no uncontrolled error.
Functions are evaluated with 40 digits and every evaluation is padded by PAD.
"""

from decimal import Decimal as D, getcontext
from functools import lru_cache

getcontext().prec = 40
PAD = D(10) ** -20
PI = D("3.141592653589793238462643383279502884197")


@lru_cache(maxsize=None)
def cos_sin(x):
    """Taylor sums for 0 <= x < 4."""
    c = s = D(0)
    term = D(1)
    for n in range(80):
        if n % 2:
            s += term if n % 4 == 1 else -term
        else:
            c += term if n % 4 == 0 else -term
        term *= x / (n + 1)
    return c, s


@lru_cache(maxsize=None)
def mean_root(t):
    """E sqrt(sin(t)^2 + cos(t)^2 cos(p)^2) over a uniform angle p.

    This is (2/pi) E(k) at modulus k = cos(t), by the arithmetic-geometric mean.
    """
    c, s = cos_sin(t)
    a, b, power, loss = D(1), s, D(1) / 2, c * c / 2
    for _ in range(9):
        a, b, half = (a + b) / 2, (a * b).sqrt(), (a - b) / 2
        power *= 2
        loss += power * half * half
    return (1 - loss) / a


def excess(t):
    """g(t) = 2 pi sin(t) (Phi(cot t) - 1)."""
    return 2 * PI * (mean_root(t) - cos_sin(t)[1])


def grid(lo, n):
    """Points from lo to just below pi/2. The omitted end has width 1e-12."""
    top = PI / 2 - D("1e-12")
    return [lo + (top - lo) * k / n for k in range(n + 1)]


def balance_lower(lo, n=1500, only_loss=False):
    """Lower bound on the integral of (4 cos q - 2) g(q) from lo to pi/2.

    With only_loss set, positive cells count as zero, so the result also
    bounds the integral from every later starting point.
    """
    points, total = grid(lo, n), D(0)
    for left, right in zip(points, points[1:]):
        factor = 4 * cos_sin(right)[0] - 2 - PAD
        value = factor * (excess(right) - PAD if factor >= 0 else excess(left) + PAD)
        total += (right - left) * (min(value, D(0)) if only_loss else value)
    # On the omitted end the integrand is at least -2 g, and g < 1 there.
    return total - D("2e-12")


def factor():
    """Midpoint value of the exact factor. Numerical display only."""
    n = 1000
    return sum(mean_root((2 * k + 1) * PI / (4 * n)) for k in range(n)) / n * PI / 2


def closed_form():
    """Gamma(1/4)^4/(16 pi^2) + 4 pi^2/Gamma(1/4)^4 through the same mean."""
    k = PI / (2 * agm(D(1), (D(1) / 2).sqrt()))
    return k * k / PI + PI / (4 * k * k)


def agm(a, b):
    for _ in range(9):
        a, b = (a + b) / 2, (a * b).sqrt()
    return a


if __name__ == "__main__":
    print("factor        ", factor())
    print("closed form   ", closed_form())
    print("N(0.86)     >=", balance_lower(D("0.86")))
    print("min N       >=", balance_lower(D("1.04"), only_loss=True))
    print("g(.02), g(.85)", excess(D("0.02")), excess(D("0.85")))
