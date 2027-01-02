"""The four inequalities of research/travel/frame_exact.md with outward rounding.

Every quantity is an interval of 34-digit decimals whose ends are rounded
outward, so the printed bounds include all rounding error. About five seconds.
"""

from decimal import Decimal as D, Context, ROUND_CEILING, ROUND_FLOOR

LOW = Context(prec=34, rounding=ROUND_FLOOR)
HIGH = Context(prec=34, rounding=ROUND_CEILING)
HALF = D("0.5")


class Span:
    """A closed interval containing the exact value."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo, self.hi = D(lo), D(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        return Span(LOW.add(self.lo, other.lo), HIGH.add(self.hi, other.hi))

    def __neg__(self):
        return Span(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        pairs = [(x, y) for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Span(min(LOW.multiply(x, y) for x, y in pairs),
                    max(HIGH.multiply(x, y) for x, y in pairs))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * Span(LOW.divide(D(1), other.hi), HIGH.divide(D(1), other.lo))

    def sqrt(self):
        # Decimal square roots round to nearest, so widen by one unit.
        slack = D("1e-33")
        lo, hi = LOW.sqrt(self.lo), HIGH.sqrt(self.hi)
        return Span(LOW.subtract(lo, HIGH.multiply(lo, slack)),
                    HIGH.add(hi, HIGH.multiply(hi, slack)))

    def size(self):
        return max(abs(self.lo), abs(self.hi))


ONE, TWO = Span(1), Span(2)
PI = Span("3.14159265358979323846264338327950", "3.14159265358979323846264338327951")


def cos_sin(x):
    """Taylor sums for 0 <= x <= 1.6. The first omitted term bounds the rest."""
    c = s = Span(0)
    term = ONE
    for n in range(60):
        signed = term if n % 4 < 2 else -term
        if n % 2:
            s = s + signed
        else:
            c = c + signed
        term = term * Span(x) / Span(n + 1)
    rest = 2 * term.size()
    return c + Span(-rest, rest), s + Span(-rest, rest)


def excess(x):
    """g(x) through the arithmetic-geometric mean, for 0 < x <= 1.6."""
    c, s = cos_sin(x)
    a, b, power, loss = ONE, s, HALF, c * c * Span(HALF)
    for _ in range(8):
        half = (a - b) * Span(HALF)
        a, b = (a + b) * Span(HALF), (a * b).sqrt()
        power *= 2
        loss = loss + Span(power) * half * half
    # The next gap is below 1e-14 and later ones are its rapidly falling squares.
    assert ((a - b) * Span(HALF)).size() < D("1e-14")
    loss = loss + Span(0, D("1e-20"))
    mean = Span(min(a.lo, b.lo), max(a.hi, b.hi))
    return TWO * PI * ((ONE - loss) / mean - s)


def balance_lower(lo, n=1000, only_loss=False):
    """Lower bound on N(lo), or on every N(q) with q >= lo if only_loss is set."""
    lo, top = D(lo), D("1.57")
    width = ((top - lo) / n).quantize(D("1e-12"))
    points = [lo + width * k for k in range(n)] + [top]
    g = [excess(p) for p in points]
    total = D(0)
    for k in range(n):
        factor = (Span(4) * cos_sin(points[k + 1])[0] - TWO).lo
        value = LOW.multiply(factor, g[k + 1].lo if factor >= 0 else g[k].hi)
        if only_loss:
            value = min(value, D(0))
        cell = points[k + 1] - points[k]
        assert cell > 0
        total = LOW.add(total, LOW.multiply(value, cell))
    # Between 1.57 and pi/2 the integrand is at least -2 g(1.57).
    end = HIGH.multiply(HIGH.multiply(D(2), g[-1].hi), D("0.0007963268"))
    return LOW.subtract(total, end)


if __name__ == "__main__":
    print("N(0.86)  >=", balance_lower("0.86"))
    print("min N    >=", balance_lower("1.04", only_loss=True))
    print("g(0.02)  >=", excess(D("0.02")).lo)
    print("g(0.85)  <=", excess(D("0.85")).hi)
