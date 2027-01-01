"""Generate and decode exact crossing prices for the eight-slot gate."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json


DEFAULT = F(1, 4)


def parameters(rho):
    rho = F(rho)
    if not 0 < rho < 1:
        raise ValueError("Expected a rational slope strictly between zero and one")
    return rho, (1-rho)/3


def point(i, bit, u, rho, alpha, inward=False):
    """Zero-based visit i. Use the far edge of the stripe if inward."""
    corner = i % 4
    e = (1, 1, -1, -1)[corner]
    previous_e = (-1, 1, 1, -1)[corner]
    a = (1, -1, -1, 1)[corner]
    z = previous_e * (u - (F(1, 2) - F(previous_e, 6)))
    v = F(1, 2) - F(e, 6) + e*(rho*z + alpha*bit)
    if inward:
        v += a * alpha/2
    xy = ((3+u, 3+v), (1+v, 3+u), (1+u, 1+v), (3+v, 1+u))[corner]
    return xy, v


def geometry(rho=DEFAULT):
    """Arguments of convex_words.Gate in label order A0 A1 B0 B1 C0 C1 D0 D1."""
    r, alpha = parameters(rho)
    corners = ((0, False), (1, False), (1, True), (0, True))
    windows = [[point(i, b, u, r, alpha, edge)[0] for u, edge in corners]
               for i in range(4) for b in range(2)]
    return dict(windows=windows, prices=[[1, 1]], rail=[1])


def validate(bits):
    if len(bits) % 4 != 1 or set(bits) - {'0', '1'}:
        raise ValueError("Expected a bit string of length 1 modulo 4")


def route(bits, rho=DEFAULT):
    """Construct the optimizer and price its coordinate travel directly."""
    validate(bits)
    r, alpha = parameters(rho)
    word, poses = [], []
    t = F(0)
    for i, b in enumerate(map(int, bits)):
        word.append(2 * (i % 4) + 1 + b)
        xy, t = point(i, b, t, r, alpha)
        poses.append(xy)
    path = [(0, 0), *poses, (0, 0)]
    travel = sum(abs(x-y) for p, q in zip(path, path[1:]) for x, y in zip(p, q))
    return dict(word=tuple(word), poses=tuple(poses), price=len(bits) + 2 + travel)


def decode(n, observed, rho=DEFAULT):
    """Recover bits within strict radius alpha / denominator(rho)**(n-1)."""
    if n <= 0 or n % 4 != 1:
        raise ValueError("Expected length 1 modulo 4")
    r, alpha = parameters(rho)
    p, q = r.numerator, r.denominator
    zero = route('0'*n, r)['price']
    step = 2 * alpha / q**(n-1)
    ticks = (F(observed) - zero) / step
    if abs(ticks - round(ticks)) == F(1, 2):
        raise ValueError("Outside strict error bound")
    code = (p+q) * round(ticks)
    power = p**n
    digits = []
    for _ in range(n):
        bit = (code * pow(power, -1, q)) % q
        if bit > 1:
            raise ValueError("Invalid digit code")
        code = (code - bit*power) // q
        power //= p
        digits.append(str(bit))
    bits = ''.join(digits)
    if route(bits, r)['price'] != zero + step*round(ticks):
        raise ValueError("No matching cyclic route")
    return bits


def approximate(bits, rho=DEFAULT, *, memory=None, grid=None):
    """Use only phase and either a suffix or quantized handle as pricing state."""
    validate(bits)
    r, alpha = parameters(rho)
    if (memory is None) == (grid is None):
        raise ValueError("Choose one of suffix length or grid subdivisions")
    if memory is not None and memory < 0 or grid is not None and grid < 1:
        raise ValueError("Expected nonnegative memory or positive grid size")
    cost = 12 + 2*(1+2*r)/(3*(1+r))
    suffix = ""
    z = F(2, 3)
    for i, b in enumerate(bits):
        cost += 3 + 2 * alpha * (-1)**(i % 2) * int(b) / (1+r)
        if grid is not None:
            z = F(round(3*grid*(r*z + alpha*int(b))), 3*grid)
        else:
            suffix = (suffix + b)[-memory:] if memory else ""
    if memory is not None:
        z = F(2, 3) if len(suffix) < memory else F(1, 3)
        for b in suffix:
            z = r*z + alpha*int(b)
    return cost + 2*r*(F(1, 3)+z)/(1+r)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rho", type=F, default=DEFAULT)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bits", default="10000")
    mode.add_argument("--decode", nargs=2, metavar=("LENGTH", "PRICE"))
    mode.add_argument("--geometry", action="store_true")
    args = parser.parse_args()
    if args.geometry:
        print(json.dumps(geometry(args.rho), default=str))
    elif args.decode:
        print(decode(int(args.decode[0]), args.decode[1], args.rho))
    else:
        print(json.dumps(route(args.bits, args.rho), default=str))
