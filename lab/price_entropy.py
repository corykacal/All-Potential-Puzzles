"""Certified growth rates for anonymous convex crossing components.

python -B lab/price_entropy.py
python -B lab/price_entropy.py --block 2
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from math import lcm

if __package__:
    from .convex_words import Gate
    from .residual_counts import Counts
    from .signed_gates import Machine
else:
    from convex_words import Gate
    from residual_counts import Counts
    from signed_gates import Machine


def subcritical(matrix):
    """For nonnegative rational M test rho(M) < 1 by solving (I-M)u = 1."""
    rows = [[Q(i == j)-x for j, x in enumerate(row)]+[Q(1)]
            for i, row in enumerate(matrix)]
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return False
        rows[i], rows[pivot] = rows[pivot], rows[i]
        line = [x/rows[i][i] for x in rows[i]]
        rows[i] = line
        for j, row in enumerate(rows):
            if j != i and row[i]:
                rows[j] = [x-row[i]*y for x, y in zip(row, line)]
    return all(row[-1] > 0 for row in rows)


def neglog(z, terms):
    """Rational bounds on -log(z) for 0 < z <= 1 via 2 atanh((1-z)/(1+z))."""
    shift = max(0, z.denominator.bit_length()-z.numerator.bit_length()-1)
    z *= 1 << shift

    def series(y):
        power, total = y, Q(0)
        for j in range(terms):
            total += 2*power/(2*j+1)
            power *= y*y
        return total, 2*power/((2*terms+1)*(1-y*y))

    a, tail = series((1-z)/(1+z))
    if shift:
        b, rem = series(Q(1, 3))
        a += shift*b
        tail += shift*rem
    return a, a+tail


def bracket(edges, bits):
    """All states are reachable. Edge keys are (positive price, destination)."""
    if type(bits) is not int or bits < 1:
        raise ValueError('Specify a positive integer precision')
    ix = {s: i for i, s in enumerate(edges)}
    scale = lcm(*(cost.denominator for row in edges.values() for cost, _ in row))
    charges = [[(int(cost*scale), ix[q], m) for (cost, q), m in row.items()]
               for row in edges.values()]

    def below(z):
        matrix = [[Q(0)]*len(ix) for s in ix]
        powers = {}
        for row, outgoing in zip(matrix, charges):
            for w, j, m in outgoing:
                if w not in powers:
                    powers[w] = z**w
                row[j] += m*powers[w]
        return subcritical(matrix)

    if max(map(lambda row: sum(row.values()), edges.values())) <= 1:
        return Q(0), Q(0)
    left, right = Q(0), Q(1)
    while scale*(right-left)*(1 << (bits+1)) > left:
        mid = (left+right)/2
        if below(mid):
            left = mid
        else:
            right = mid
    terms = bits+scale.bit_length()+1
    while True:
        lo, hi = scale*neglog(right, terms)[0], scale*neglog(left, terms)[1]
        if (hi-lo)*(1 << bits) <= 1:
            return lo, hi
        terms *= 2


def rate(machine, bits=24):
    """Finite residual pricing, e.g. a proven exact pose grid."""
    return bracket(Counts(machine).edges, bits)


def words(k, n):
    stack = [()]
    while stack:
        w = stack.pop()
        if len(w) == n:
            yield w
        else:
            for a in range(k):
                if not w or a != w[-1]:
                    stack.append(w+(a,))


def block_rate(gate, n, bits=24):
    """One-meter rational Gate. Only the LP blocks of length n are enumerated."""
    if len(gate.rail) != 1 or type(n) is not int or n < 1:
        raise ValueError('Use one meter and a positive integer block length')
    k, rail = len(gate.windows), gate.rail[0]
    if k < 3:
        return Q(0), Q(0)
    rates = gate.prices[0]

    def distance(a, b):
        return sum(c*abs(x-y) for x, y, c in zip(a, b, rates))

    low, high = [], []
    for w in gate.windows:
        radii = [distance(p, (0,)*gate.d) for p in w]
        low.append(min(radii))
        high.append(max(radii))
    seams = {}
    for i, x in enumerate(gate.windows):
        for j, y in enumerate(gate.windows):
            if i != j:
                floor = sum(c*max(0, min(a)-max(b), min(b)-max(a))
                            for a, b, c in zip(zip(*x), zip(*y), rates))
                seams[i, j] = floor, max(distance(a, b) for a in x for b in y)
    cheap = {i: Counter() for i in range(k)}
    dear = {i: Counter() for i in range(k)}
    for w in words(k, n):
        a, b = w[0], w[-1]
        cost = gate.solve([x+1 for x in w])['costs'][0]-2*rail
        lower = max(n*rail, cost-high[a]-high[b])
        upper = cost-low[a]-low[b]
        for i in range(k):
            if i != a:
                lo, hi = seams[i, a]
                cheap[i][lower+lo, b] += 1
                dear[i][upper+hi, b] += 1
    if cheap == dear:
        return bracket(cheap, bits)
    return bracket(dear, bits)[0], bracket(cheap, bits)[1]


def examples():
    """The same two-label bills, with or without the through-trip surcharge."""
    for c in [[(1, 1, 0)], [(1, 0, 1), (0, 1, 1)]]:
        yield [[(1, 0, 0)], [(0, 1, 0)], c]


def decimal(x, upper=False):
    # Round outwards to preserve the certificate.
    n = x*10**9
    v = -(-n//1) if upper else n//1
    return f'{v//10**9}.{v%10**9:09d}'


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--block', type=int, help='use length-n rational LP bounds')
    cli.add_argument('--bits', type=int, default=24, help='precision per spectral root')
    args = cli.parse_args()
    if args.bits <= 0 or (args.block is not None and args.block <= 0):
        cli.error('block lengths and precision must be positive')
    units = [1, 1, 1]
    for name, windows in zip(('point', 'segment'), examples()):
        if args.block is None:
            low, high = rate(Machine(windows, units, 1), args.bits)
        else:
            low, high = block_rate(Gate(windows, [units], [1]), args.block, args.bits)
        print(f'{name}  [{decimal(low)}, {decimal(high, True)}] nats per budget unit')
