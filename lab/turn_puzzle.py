"""Two Stops. Exact crank and selector schedules for a stack of rolling disks.

python -B lab/turn_puzzle.py
python -B lab/turn_puzzle.py --stages 5 --negative --reverse-order
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb


@dataclass(frozen=True)
class Root:
    """a + b sqrt(2). Only the arithmetic needed by the two solutions."""
    a: Q = Q(0)
    b: Q = Q(0)

    def __add__(self, other):
        return Root(self.a + other.a, self.b + other.b)

    def __mul__(self, other):
        if not isinstance(other, Root):
            return Root(self.a * other, self.b * other)
        return Root(self.a * other.a + 2*self.b * other.b,
                    self.a * other.b + self.b * other.a)

    def __str__(self):
        if not self.b:
            return str(self.a)
        lead = str(self.a) if self.a else ""
        sign = (" - " if lead else "-") if self.b < 0 else (" + " if lead else "")
        factor = "" if abs(self.b) == 1 else f"{abs(self.b)}*"
        return f"{lead}{sign}{factor}sqrt(2)"


ONE = Root(Q(1))
S = Root(b=Q(1, 2))  # cos(45 degrees)


def optimum(n, counted=False):
    """Crank turns with allowance 180 degrees. Counted means zero net lower lifts."""
    if n < 3:
        raise ValueError("at least three stages")
    power = n // 2 - 1 + (n - 1 if counted else 0)
    return (ONE if n % 2 == 0 else S * 2) * 2**power


def solution(n, sign=1, first=1):
    """Two stops as (cosine, signed crank turns)."""
    if sign not in (-1, 1) or first not in (-1, 1):
        raise ValueError("sign and first must each be +1 or -1")
    half = optimum(n) * Q(sign, 2)
    return [(S * side, half * side**n) for side in (first, -first)]


def clicks(degrees):
    """Optimal four-stage play in the five-click variant. No play below 60."""
    if degrees < 0:
        raise ValueError("negative selector allowance")
    if degrees < 60:
        return []
    if degrees < 240:
        return [(ONE*Q(1, 2), ONE*8)]
    return [(ONE, ONE*Q(1, 3)), (ONE*Q(-1, 2), ONE*Q(8, 3))]


def replay(n, stops):
    """Read all n+1 real lifts for crank motion at fixed selector stops."""
    lifts = [Root()] * (n+1)
    for x, turns in stops:
        for j in range(n+1):
            lifts[j] = lifts[j] + turns
            turns = turns * x
    return lifts


def envelope(n):
    """Weights and exponents of |x|^p (1-x^2)^q in the sharp estimate."""
    if n < 3:
        raise ValueError("at least three stages")
    r, odd = divmod(n, 2)
    a, num = divmod(2*r - odd, 4)
    return [(Q(w, 4), odd + 2*j, r - j)
            for w, j in ((4-num, a), (num, a+1)) if w]


def counted_turns(n):
    """Use x_i=cos(i*pi/n)/sqrt(2). The two endpoint weights are halved."""
    unit = optimum(n, counted=True) * Q(1, n)
    return [unit * Q((-1)**i, 2 if i in (0, n) else 1) for i in range(n+1)]


def counted_lifts(n):
    """Exact cosine-power sum via the 2n-th roots of unity, avoiding floats."""
    result, scale = [], optimum(n, counted=True)
    for k in range(n+1):
        terms = sum(comb(k, i) for i in range(k+1) if (k-2*i-n) % (2*n) == 0)
        result.append(scale * Q(terms, 2**k))
        scale = scale * S
    return result


def runs(parts):
    """Normalize a balanced crank record. Each side totals 1/2 of the crank."""
    record = []
    for side, amount in parts:
        length = Q(amount)
        if side not in (-1, 1) or length < 0:
            raise ValueError("bad side or negative length")
        if not length:
            continue
        if record and record[-1][0] == side:
            length += record.pop()[1]
        record.append((side, length))
    for side in (-1, 1):
        if sum(x for j, x in record if j == side) != Q(1, 2):
            raise ValueError("the two stops need equal shares of a unit record")
    return tuple(record)


def prefix(record, side, share):
    """Move a fraction of one stop's crank work to a new first visit."""
    f = Q(share)
    if not 0 <= f <= 1:
        raise ValueError("expected a fraction in [0, 1]")
    return runs([(side, f/2)] +
                [(j, x*(1-f) if j == side else x) for j, x in runs(record)])


def moments(record, r):
    """Coordinates of a record on the moment-body boundary in R^r."""
    out = [Q()] * r
    t = Q()
    for sign, duration in runs(record):
        for j in range(1, r+1):
            out[j-1] += sign*((t+duration)**(j+1) - t**(j+1))/(j+1)
        t += duration
    return tuple(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stages", type=int, default=4)
    parser.add_argument("--clicks", type=Q, metavar="DEGREES",
                        help="five carriage detents, four stages, selector allowance")
    parser.add_argument("--negative", action="store_true", help="finish at minus half a turn")
    parser.add_argument("--reverse-order", action="store_true", help="visit 135 degrees first")
    args = parser.parse_args()
    n = args.stages
    if n < 3:
        parser.error("--stages must be at least 3")
    if args.clicks is not None:
        if n != 4 or args.clicks < 0 or args.reverse_order or args.negative:
            parser.error("use --clicks with nonnegative degrees and default settings")
        stops = clicks(args.clicks)
        if not stops:
            print("No winning motion")
            return
        for x, turns in stops:
            print(f"  Carriage {x}, crank {turns} turns")
        print("Net turns", *map(str, replay(n, stops)))
        print("Minimum crank travel", sum((y for x, y in stops), Root()))
        return
    sign = -1 if args.negative else 1
    stops = solution(n, sign, -1 if args.reverse_order else 1)
    print("Return to 90 degrees after these stops")
    for x, turns in stops:
        print(f"  {45 if x == S else 135} degrees, {turns} crank turns")
    print("Net turns", *map(str, replay(n, stops)))
    print("Minimum crank travel", optimum(n))
    print("With lower turn counters at zero and the same 180 degree allowance")
    weights = counted_turns(n)
    if args.reverse_order:
        weights.reverse()
    direction = "n to 0" if args.reverse_order else "0 to n"
    print(f"  Set cos(angle) to cos(i*pi/n)/sqrt(2) for i from {direction}")
    print("  Crank", *(str(w*sign) for w in weights))
    print("  Net turns", *(str(y*sign) for y in counted_lifts(n)))
    print("  Minimum crank travel", optimum(n, counted=True))


if __name__ == "__main__":
    main()
