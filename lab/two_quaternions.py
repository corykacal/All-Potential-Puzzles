"""One pair of permutations whose readout X^t Y^t (XY)^(-t) returns Q8 x Q8, and its relatives.

Matrices are 4-tuples in row order with determinant one modulo a prime p and act on columns.
Permutations are tuples of images. Products act rightmost first.
"""

from math import gcd


UNITS = ("1", "i", "j", "k")
ONE = (1, 0, 0, 1)


def mul(a, b, p):
    return ((a[0]*b[0] + a[1]*b[2]) % p, (a[0]*b[1] + a[1]*b[3]) % p,
            (a[2]*b[0] + a[3]*b[2]) % p, (a[2]*b[1] + a[3]*b[3]) % p)


def inverse(a, p):
    return a[3], -a[1] % p, -a[2] % p, a[0]


def negate(a, p):
    return tuple(-x % p for x in a)


def power(a, n, p):
    out = ONE
    while n:
        if n % 2:
            out = mul(out, a, p)
        a = mul(a, a, p)
        n //= 2
    return out


def controls(p, x, z):
    """X, Y, Z with product one, traces x and z, and Y a translation fixing the column (1,0)."""
    third = (0, p-1, 1, z % p)
    second = (1, (x-z) % p, 0, 1)
    return inverse(mul(second, third, p), p), second, third


def readout(p, x, z, t):
    a, b, c = controls(p, x, z)
    return mul(mul(power(a, t, p), power(b, t, p), p), power(c, t, p), p)


def order(a, p):
    n, b = 1, a
    while b != ONE:
        b, n = mul(b, a, p), n+1
    return n


def period(p, x, z):
    """The least T for which X^T, Y^T and Z^T are all 1 or -1, so that D(t+T) is D(t) or -D(t)."""
    t = 1
    for g in controls(p, x, z):
        n = order(g, p)
        if n % 2 == 0:                          # the only element of order two is -1
            n //= 2
        t *= n // gcd(t, n)
    return t


class Plane:
    """Nonzero columns modulo p, two columns being one slot when they differ by an odd-order scalar."""

    def __init__(self, p):
        self.p = p
        odd = p-1
        while odd % 2 == 0:
            odd //= 2
        self.scalars = sorted({pow(r, (p-1)//odd, p) for r in range(1, p)})
        self.index, self.slots = {}, []
        for u in range(p):
            for w in range(p):
                if (u or w) and (u, w) not in self.index:
                    for s in self.scalars:
                        self.index[s*u % p, s*w % p] = len(self.slots)
                    self.slots.append((u, w))

    def action(self, g):
        p = self.p
        return tuple(self.index[(g[0]*u + g[1]*w) % p, (g[2]*u + g[3]*w) % p]
                     for u, w in self.slots)


def compose(f, g):
    return tuple(f[i] for i in g)


def invert(f):
    out = [0]*len(f)
    for i, j in enumerate(f):
        out[j] = i
    return tuple(out)


def repeat(f, n):
    out = tuple(range(len(f)))
    while n:
        if n % 2:
            out = compose(out, f)
        f = compose(f, f)
        n //= 2
    return out


def scan(first, second, t):
    """The whole returned permutation X^t Y^t (XY)^(-t)."""
    both = invert(compose(first, second))
    return compose(compose(repeat(first, t), repeat(second, t)), repeat(both, t))


def join(*perms):
    """Act on disjoint blocks of slots."""
    out = []
    for f in perms:
        base = len(out)
        out.extend(base + i for i in f)
    return tuple(out)


# p, traces x and z, and the address in one sign period of 1, i, j, k and of -1, -i, -j, -k.
FIRST = (23, 5, 6, (0, 38, 544, 506), (1012, 1050, 1556, 1518))
SECOND = (53, 4, 27, (0, 744, 7474, 6730), (6202, 1324, 1272, 6150))


def times(a, b):
    """Multiply signed units (s, u) with s in {0, 1} and u in 0..3 for 1, i, j, k."""
    (s, u), (r, v) = a, b
    if not u or not v:
        return (s+r) % 2, u+v
    if u == v:
        return (s+r+1) % 2, 0
    w = 6-u-v
    return (s+r+((u, v) not in ((1, 2), (2, 3), (3, 1)))) % 2, w


def local(row, a):
    return row[3+a[0]][a[1]]


def combine(s, m, t, n):
    """The least nonnegative address congruent to s modulo m and to t modulo n."""
    g = gcd(m, n)
    if (t-s) % g:
        raise ValueError("incompatible addresses")
    return (s + m*((t-s)//g * pow(m//g, -1, n//g) % (n//g))) % (m//g*n)


def address(a, b):
    """Where the 264-slot kit returns the pair of signed units (a, b)."""
    sizes = [2*period(*row[:3]) for row in (FIRST, SECOND)]
    return combine(local(FIRST, a), sizes[0], local(SECOND, b), sizes[1])


def kit():
    """The two permutations of 264 slots."""
    planes = [Plane(row[0]) for row in (FIRST, SECOND)]
    moves = [controls(*row[:3]) for row in (FIRST, SECOND)]
    return tuple(join(*(s.action(m[i]) for s, m in zip(planes, moves))) for i in (0, 1))


# Merging the sign with a clock. The clock has two rows of n slots, n even. Its half turn is identified
# with the sign of a matrix block, so the answers form the group (Z/n x B)/<(n/2, -1)>.
PAULI = (11, 1, 3, 4)                           # p, traces x and z, n
MODULAR = (11, 1, 3, 8)
SEMIDIHEDRAL = (79, 5, 30, 4)
FOUR = ((3, 10, 10, 8), (5, 7, 1, 6))           # i and j modulo 11
EIGHT = ((30, 78, 78, 58), (1, 30, 21, 78))     # u and f modulo 79, u^4 = f^2 = -1, f u f^-1 = u^-1


def clock(n):
    """At length 2j the pass turns the first row by j and the second row by -j."""
    swap = [n+q for q in range(n)] + list(range(n))
    return tuple([n + (q+1) % n for q in range(n)] + list(range(n))), tuple(swap)


def pairs(f, g, flip, flop):
    """Act on pairs of slots, where flipping both parts leaves a pair unchanged."""
    names, index = [], {}
    for a in range(len(f)):
        for b in range(len(g)):
            if (a, b) not in index:
                index[a, b] = index[flip[a], flop[b]] = len(names)
                names.append((a, b))
    return tuple(index[f[a], g[b]] for a, b in names)


def merged_kit(p, x, z, n):
    """The two permutations for the clock of n merged with the matrix block."""
    plane = Plane(p)
    half = tuple(q//n*n + (q+n//2) % n for q in range(2*n))
    sign = plane.action(negate(ONE, p))
    return tuple(pairs(f, plane.action(g), half, sign)
                 for f, g in zip(clock(n), controls(p, x, z)))


def even_places(p, x, z):
    """The first even length of every matrix that occurs at an even length."""
    steps = [mul(g, g, p) for g in controls(p, x, z)]
    row, out = [ONE]*3, {}
    for t in range(0, 2*period(p, x, z), 2):
        out.setdefault(mul(mul(row[0], row[1], p), row[2], p), t)
        row = [mul(r, g, p) for r, g in zip(row, steps)]
    return out


def merged_address(block, turn, g, places=None):
    """An even length whose answer is the class of (turn, g)."""
    p, x, z, n = block
    places = places or even_places(p, x, z)
    if g not in places:
        g, turn = negate(g, p), turn + n//2
    return combine(places[g], 2*period(p, x, z), 2*turn % (2*n), 2*n)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("first", nargs="?", help="1, i, j or k, with an optional leading minus written as -")
    parser.add_argument("second", nargs="?")
    args = parser.parse_args(["--"] + __import__("sys").argv[1:])
    names = {("-" if s else "") + UNITS[u]: (s, u) for s in (0, 1) for u in range(4)}
    for left, a in names.items():
        for right, b in names.items():
            if args.first in (None, left) and args.second in (None, right):
                print(f"{left:>2} {right:>2} {address(a, b):>9}")
