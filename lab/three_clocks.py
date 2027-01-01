"""Three Clocks. Solve a target with three linked trays or enumerate the hardest target."""
from argparse import ArgumentParser
from itertools import product
from math import gcd, prod

if __package__:
    from .tilt_board import CODES, binary, direct, trace
else:
    from tilt_board import CODES, binary, direct, trace


def tables(n):
    if n < 3 or n % 2 == 0:
        raise ValueError('Use an odd size at least three')
    f, g = list(range(n)), list(range(n))
    for i in range(n-1):
        row = g if i % 2 else f
        row[i], row[i+1] = i+1, i
    return tuple(f), tuple(g)


def pad(j):
    return 10*j, 2*(j % 2)


def strip(n):
    """Eleven rows of cells. Disjoint pairs share cap rows."""
    cells = set()

    def line(x, y, u, v):
        assert x == u or y == v
        cells.update(product(range(min(x, u), max(x, u)+1),
                             range(min(y, v), max(y, v)+1)))

    for bit, row in enumerate(tables(n)):
        for i, j in enumerate(row):
            x, y = pad(i)
            height = (-4 if i < j else -2) if bit else (6 if i < j else 4)
            u = 10*max(i, j) + (6 if i == j else 4 if i < j else 2)
            line(x, y, x, height)
            line(x, height, u, height)
            line(u, height, u, pad(j)[1])
            line(x, y, x+18, y)
    return frozenset(cells)


def signed(index):
    return (index+1)//2 if index % 2 else -index//2


def distance(sizes, goals):
    """Simultaneous positions after alternating pair swaps, in four-tilt letters."""
    if not sizes or len(sizes) != len(goals):
        raise ValueError('Give each tray a goal')
    m = prod(sizes)
    r = 0
    for n, i in zip(sizes, goals):
        if n < 3 or n % 2 == 0 or not 0 <= i < n or gcd(m//n, n) != 1:
            raise ValueError('Need pairwise coprime odd sizes and valid goals')
        r += signed(i)*(m//n)*pow(m//n, -1, n)
    r %= m
    return 2*r-1 if 1 <= r <= m//2 else 2*((-r) % m)


def profile(sizes, goals):
    whole = distance(sizes, goals)
    partial = tuple(distance(sizes[:i]+sizes[i+1:], goals[:i]+goals[i+1:])
                    for i in range(len(sizes)))
    return whole, partial


def closest_max_gap(sizes):
    """First worst-omission cost at the additive bound, for comparable sizes.

    Scan a single interval starting at the sharp omission span. Return
    the cost in letters and the target indices for all trays.
    """
    if len(sizes) < 2 or max(sizes) >= 2*min(sizes):
        raise ValueError('Use at least two sizes with max less than twice min')
    distance(sizes, (0,)*len(sizes))  # validate coprimality and parity
    m = prod(sizes)
    hi, lo = m//min(sizes), m//max(sizes)
    for w in range((hi-lo)//2, hi):
        t = signed(m-hi+w)
        goals = []
        for n in sizes:
            s = t % n
            goals.append(2*s-1 if 1 <= s <= n//2 else 2*((-s) % n))
        if all(goals):
            return w, tuple(goals)
    raise AssertionError('The last pad on every tray always attains the bound')


def search(sizes):
    """Minimize the worst omission cost, then maximize complete cost."""
    candidates = []
    for goals in product(*(range(1, n) for n in sizes)):
        whole, partial = profile(sizes, goals)
        worst = max(partial)
        if worst < whole:
            candidates.append((worst, -whole, goals))
    if not candidates:
        raise ValueError('No goal requires more effort than every omission')
    return min(candidates)[2]


def solve(m=5, enumerate_goals=False, check=False):
    sizes = (m-2, m, m+2)
    goals = search(sizes) if enumerate_goals else (2, 1, 2)
    steps, omitted = profile(sizes, goals)
    print('tray sizes', sizes, 'target pads', goals)
    print('optimal tilts', 4*steps)
    print('optimal tilts omitting each tray in turn', *(4*x for x in omitted))
    print('repeat', ''.join(CODES), 'for', steps//2, 'pairs then', CODES[0] if steps%2 else 'stop')
    if check:
        a = binary([tables(n) for n in sizes], (0,)*3)
        b = direct([strip(n) for n in sizes], (pad(0),)*3)
        target = tuple(map(pad, goals))
        if a[goals][:2] != (steps, 1) or b[target][:2] != (4*steps, 1):
            raise AssertionError('One of the two independent searches disagrees')
        if ''.join(trace(b, target)) != ''.join(CODES[i%2] for i in range(steps)):
            raise AssertionError('Unexpected shortest sequence')
        print('searched', len(a), 'port tuples and', len(b), 'settled positions')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('m', nargs='?', type=int, default=5)
    parser.add_argument('--search', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    solve(args.m, args.search, args.check)
