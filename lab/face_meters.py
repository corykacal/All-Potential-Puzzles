"""Build universal labeled tests with a minimum number of adjustable readings."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import comb

if __package__:
    from .filtration import compile_board, parse
    from .test_solid_surface import Solid
else:
    from filtration import compile_board, parse
    from test_solid_surface import Solid


def symmetric_chains(n):
    """Symmetric saturated chains represented by bitmasks, including the empty set."""
    chains = [(0,)]
    for i in range(n):
        out = []
        for c in chains:
            upper = tuple(m | (1 << i) for m in c)
            out.append(c+(upper[-1],))
            if len(c) > 1:
                out.append(upper[:-1])
        chains = out
    return chains


def weights(chain, n):
    order = sorted(range(n), key=lambda i: next(
        (j for j, face in enumerate(chain) if face & (1 << i)), len(chain)))
    return {i: F(1, 2**j) for j, i in enumerate(order)}


def universal(n):
    """Unchanged housing for all complexes on a labeled ground set."""
    if type(n) is not int or n < 1:
        raise ValueError('Supply a nonempty ground set')
    return Solid(n, tuple(weights(c, n) for c in symmetric_chains(n)))


def budgets(board, facets):
    """Each facet is an integer bitmask on the labeled ground set."""
    n = board.n
    facets = tuple(facets)
    if any(type(f) is not int or not 0 < f < 2**n for f in facets):
        raise ValueError('Each listed facet must be a nonempty n-bit mask')
    caps = []
    for chain, row in zip(symmetric_chains(n), board.groups, strict=True):
        limit = sum(row.values())
        for face in chain:
            if face and not any((face & f) == face for f in facets):
                limit = sum(v for i, v in row.items() if face & (1 << i))-F(1, 2**(n-1))
                break
        caps.append(limit)
    return board.limits(caps)


def graded(data):
    """Exactly one adjustable cap per input coordinate, including empty levels."""
    levels, _ = parse(data, allow_empty=True)
    nodes = []
    permanent = []
    if any(levels.values()):
        board = compile_board(data)
        nodes = [c['grade'] for c in board['controls']]
        allowed = set(board['allowed_pairs'])
        permanent = [p for p in combinations(range(len(nodes)), 2) if p not in allowed]
        fixed = [1]*len(permanent)
    else:
        permanent = [(0,)]
        fixed = [0]
    n = max(1, len(nodes))
    ranks = []
    for column in zip(*levels):
        values = sorted(set(column))
        ranks.append({v: F(1, (n+1)**(len(values)-1-i)) for i, v in enumerate(values)})
    rows = [{i: scale[v[j]] for i, v in enumerate(nodes)} for j, scale in enumerate(ranks)]
    model = Solid(n, tuple(permanent+rows))
    return model, {g: model.limits(fixed+[n*scale[v] for v, scale in zip(g, ranks)])
                   for g in levels}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, default=4)
    parser.add_argument('facets', nargs='*', type=int, help='bitmask facets')
    args = parser.parse_args()
    model = universal(args.n)
    print('adjustable meters', comb(args.n, args.n//2), 'fixed meters', 2)
    print('caps', *budgets(model, args.facets))
    print('convex regions', sum(1 for _ in model.cells()))
