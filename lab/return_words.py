"""Affordable plays through a gate with finitely many isolated crossing settings."""
from argparse import ArgumentParser
from itertools import product
import json


def distances(settings, prices):
    """The reset pose is index zero. Each row of prices specifies a meter."""
    poses = [(0,)*len(prices[0]), *settings]
    if not settings or len(set(map(tuple, poses))) != len(poses):
        raise ValueError('Use distinct nonzero crossing settings.')
    if any(min(x) < 0 or len(x) != len(poses[0]) for x in poses) or any(
            min(row) <= 0 or len(row) != len(poses[0]) for row in prices):
        raise ValueError('Use nonnegative settings and positive prices.')
    return [[tuple(sum(p*abs(a-b) for p, a, b in zip(row, s, t)) for row in prices)
             for t in poses] for s in poses]


def price(word, rail, tables):
    if not word or len(word) % 2 != 1 or not all(0 < i < len(tables) for i in word):
        raise ValueError('Use a nonempty odd word on the specified crossings.')
    path = (0, *word, 0)
    return tuple(p*(len(word)+2) + sum(tables[i][k][j] for i, k in zip(path, path[1:]))
                 for j, p in enumerate(rail))


def components(rail, tables, budget):
    """Prune a subtree as soon as the cheapest possible return exceeds a cap."""
    if not rail or len(rail) != len(budget) or len(rail) != len(tables[0][0]) or min(rail) <= 0:
        raise ValueError('Use one positive rail price per meter.')
    stack = [((), tuple(2*p for p in rail))]
    while stack:
        word, spent = stack.pop()
        prev = word[-1] if word else 0
        for i in range(1, len(tables)):
            if i == prev:
                continue
            s = tuple(a+b+c for a, b, c in zip(spent, rail, tables[prev][i]))
            if any(a+b > cap for a, b, cap in zip(s, tables[i][0], budget)):
                continue
            child = word+(i,)
            if len(child) % 2:
                yield child
            stack.append((child, s))


def lost_frontier(rail, tables):
    """Minimal caps at which a word can first be lost to independent handles."""
    out = {}
    for i, j, k in product(range(1, len(tables)), repeat=3):
        if i == j or j == k:
            continue
        if any(tables[a][b][0] < tables[a][0][0]+tables[0][b][0] for a, b in [(i, j), (j, k)]):
            out.setdefault(price((i, j, k), rail, tables), (i, j, k))
    return {p: out[p] for p in out if not any(
        q != p and all(a <= b for a, b in zip(q, p)) for q in out)}


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--heights', nargs='+', type=int, default=[1, 2])
    cli.add_argument('--budget', type=int, default=9)
    args = cli.parse_args()
    rail = [1]
    n = len(args.heights)
    original = distances([(h,) for h in args.heights], [[1]])
    exclusive = distances([[int(i == k) for k in range(n)] for i in range(n)], [args.heights])
    print(json.dumps({'labels_from_one': args.heights,
                      'shared_slider': list(components(rail, original, [args.budget])),
                      'independent': list(components(rail, exclusive, [args.budget])),
                      'first_losses': list(lost_frontier(rail, original).items())}, indent=2))
