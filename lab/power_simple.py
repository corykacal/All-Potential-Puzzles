"""Look up an even permutation of five symbols with three synchronized powers."""

from math import isqrt


P = 109
I = (1, 0, 0, 1)
X = (40, 107, 108, 90)
Y = (1, 90, 0, 1)
Z = (0, 108, 1, 40)
ORDERS = (54, 109, 55)
PERIOD = 54 * 109 * 55
FIVE = (1, 2, 3, 4, 0)
THREE = (4, 1, 0, 3, 2)
H = (31, 89, 20, 68)
K = (10, 42, 16, 100)


def mul(left, right, p=P):
    a, b, c, d = left
    e, f, g, h = right
    return ((a*e + b*g) % p, (a*f + b*h) % p,
            (c*e + d*g) % p, (c*f + d*h) % p)


def project(g, p=P):
    return min(g, tuple(-x % p for x in g))


def inverse(g, p=P):
    a, b, c, d = g
    return d, -b % p, -c % p, a


def powers(g, length, p=P):
    v = I
    for _ in range(length):
        yield v
        v = mul(v, g, p)


def compose(left, right):
    return tuple(left[i] for i in right)


def five_table():
    """Compute the 60 paired words, checking every generator edge."""
    queue = [tuple(range(5))]
    table = {queue[0]: I}
    for perm in queue:
        for step, matrix in ((FIVE, H), (THREE, K)):
            key = compose(perm, step)
            value = project(mul(table[perm], matrix))
            if key not in table:
                table[key] = value
                queue.append(key)
            elif table[key] != value:
                raise ValueError("inconsistent generator edge")
    if len(table) != 60 or len(set(table.values())) != 60:
        raise ValueError("expected a faithful table")
    return table


def _column(matrix):
    u, _, v, _ = matrix
    return min((u, v), (-u % P, -v % P))


_LEFT = {_column(g): (a, inverse(g)) for a, g in enumerate(powers(X, ORDERS[0]))}
_RIGHT = tuple(powers(inverse(Z), ORDERS[2]))
_CRT = tuple((PERIOD//m)*pow(PERIOD//m, -1, m) for m in ORDERS)


def addresses(g):
    """All preimages of an SL2 matrix up to sign, in one period."""
    g = tuple(x % P for x in g)
    if len(g) != 4 or (g[0]*g[3] - g[1]*g[2]) % P != 1:
        raise ValueError("expected a determinant-one matrix modulo 109")
    result = []
    for c, z_inv in enumerate(_RIGHT):
        gz = mul(g, z_inv)
        match = _LEFT.get(_column(gz))
        if match is not None:
            a, x_inv = match
            sign, upper, _, _ = mul(x_inv, gz)
            b = sign * upper * pow(Y[1], -1, P) % P
            result.append(sum(t*r for t, r in zip(_CRT, (a, b, c))) % PERIOD)
    return sorted(result)


def spectrum(p, x, z):
    """Counts of elements with zero, one and two addresses for valid traces."""
    if p < 5 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError("expected a prime at least five")
    n, m = (p-1)//2, (p+1)//2
    def chi(d):
        return {0: 0, 1: 1, p-1: -1}[pow(d, n, p)]
    u, v = x*x-4, z*z-4
    if (chi(u), chi(v)) != (1, -1):
        raise ValueError("expected split and nonsplit traces")
    for trace, size in ((x, n), (z, m)):
        companion = (0, p-1, 1, trace % p)
        if any(project(g, p) == I for i, g in enumerate(powers(companion, size, p)) if i):
            raise ValueError("trace does not give full projective order")
    s = sum(chi((4+u*d*d)*(4+v*d*d)) for d in range(p))
    differences = (p-4+s)//2
    two = n*m*differences//2
    return n*m*p+two, n*m*p-2*two, two


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("permutation", nargs="?", help="images of 0..4, e.g. 41032")
    args = parser.parse_args()
    for perm, g in sorted(five_table().items()):
        label = "".join(map(str, perm))
        if args.permutation is None or args.permutation == label:
            print(label, *addresses(g))
            if args.permutation is not None:
                break
    else:
        if args.permutation is not None:
            parser.error("expected an even permutation of 01234")
