"""Compile a finite diagram of simplicial maps into one reversible gate.

python -B lab/filtration.py --turns ++-
python -B lab/filtration.py --example square --show input
python -B lab/filtration.py --stdin --show model < diagram.json

Grades are tuples of nonnegative integers. A resource limit b uses the
travel budget 3*rail_price + 2*(1+b), component by component.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
import sys


def below(x, y):
    return all(i <= j for i, j in zip(x, y, strict=True))


def cycle(n):
    return [[i, (i+1) % n] for i in range(n)]


def turns(word):
    if not word or set(word) - set('+-'):
        raise ValueError('Give a nonempty sequence of + and - turns.')
    image = [j for sign in word for j in ([0, 1, 2] if sign == '+' else [0, 2, 1])]
    return {'levels': [[[0], cycle(len(image))], [[1], cycle(3)]],
            'arrows': [[[0], [1], image]]}


def square():
    # Four points with the two projections to pairs, then a common point.
    return {'levels': [[[0, 0], [[0], [1], [2], [3]]],
                       [[0, 1], [[0], [1]]], [[1, 0], [[0], [1]]],
                       [[1, 1], [[0]]]],
            'arrows': [[[0, 0], [0, 1], [0, 0, 1, 1]],
                       [[0, 0], [1, 0], [0, 1, 0, 1]],
                       [[1, 0], [1, 1], [0, 0]], [[0, 1], [1, 1], [0, 0]]]}


def faces(facets):
    output = set()
    for simplex in facets:
        if (not simplex or any(type(i) is not int or i < 0 for i in simplex)
                or len(set(simplex)) != len(simplex)):
            raise ValueError('Use nonempty simplices of distinct nonnegative integer IDs.')
        for k in range(1, len(simplex)+1):
            output.update(combinations(sorted(simplex), k))
    return output


def image(f, arrow):
    return tuple(sorted({arrow[x] for x in f}))


def parse(data, *, allow_empty=False):
    levels, vertices, arrows = {}, {}, {}
    for raw, facets in data['levels']:
        g = tuple(raw)
        if (not g or any(type(x) is not int or x < 0 for x in g)
                or g in levels or (levels and len(g) != len(next(iter(levels))))):
            raise ValueError('Use distinct equal-length nonnegative integer grades.')
        levels[g] = faces(facets)
        ids = sorted(f[0] for f in levels[g] if len(f) == 1)
        if ids != list(range(len(ids))):
            raise ValueError('Local IDs must start at zero and have no gaps.')
        vertices[g] = tuple(ids)
        arrows[g, g] = tuple(ids)
    if not levels or (not allow_empty and not any(levels.values())):
        raise ValueError('Supply at least one nonempty level.')
    for a, b, mapping in data['arrows']:
        g, h, m = tuple(a), tuple(b), tuple(mapping)
        if (g not in levels or h not in levels or not below(g, h) or g == h
                or (g, h) in arrows or len(m) != len(vertices[g])
                or any(type(i) is not int or i not in vertices[h] for i in m)
                or any(image(f, m) not in levels[h] for f in levels[g])):
            raise ValueError('Invalid, duplicate or nonsimplicial arrow.')
        arrows[g, h] = m
    # Every intermediate grade cuts the coordinate sum gap strictly.
    pairs = sorted(((g, h) for g in levels for h in levels if g != h and below(g, h)),
                   key=lambda gh: sum(gh[1])-sum(gh[0]))
    for g, h in pairs:
        if not levels[g]:
            arrows[g, h] = ()
        for k in levels:
            if k in (g, h) or not (below(g, k) and below(k, h)):
                continue
            composite = tuple(arrows[k, h][i] for i in arrows[g, k])
            if arrows.setdefault((g, h), composite) != composite:
                raise ValueError('The diagram does not commute on vertices.')
        if (g, h) not in arrows:
            raise ValueError(f'Missing map from {g} to {h}.')
    return levels, arrows


def compile_board(data):
    levels, arrows = parse(data)
    nodes = [(g, f) for g in sorted(levels)
             for f in sorted(levels[g], key=lambda f: (len(f), f))]
    # IDs are a linear extension. Two simultaneously positive handles
    # must be comparable. Thus pair tests suffice at every dimension.
    pairs = []
    for i, (g, f) in enumerate(nodes):
        for j in range(i+1, len(nodes)):
            h, t = nodes[j]
            if below(g, h) and set(image(f, arrows[g, h])).issubset(t):
                pairs.append((i, j))
    limit = [max(row) for row in zip(*levels)]
    return {'rail': [0, 3], 'gate_open_interval': [1, 2],
            'max_grade': limit, 'rail_price': [x+1 for x in limit],
            'controls': [{'grade': g, 'face': f, 'prices': [1+x for x in g]}
                         for g, f in nodes],
            'allowed_pairs': pairs,
            'rule': 'Inside gate require sum 1 and pairwise allowed support. '
                    'Else require sum at most 1. All handles nonnegative.',
            'endpoints': 'Rail 0 to 3 with all handles down at both ends.'}


def chains(board, grade):
    """Enumerate the discrete core. The model itself needs only the pair list."""
    outgoing = [set() for _ in board['controls']]
    for i, j in board['allowed_pairs']:
        outgoing[i].add(j)
    def extend(prefix, remaining):
        for i in sorted(remaining):
            yield prefix+(i,)
            yield from extend(prefix+(i,), remaining & outgoing[i])
    return extend((), {i for i, x in enumerate(board['controls']) if below(x['grade'], grade)})


def summary(board, levels):
    result = []
    for g in sorted(levels):
        counts = Counter(len(f) for f in chains(board, g))
        result.append({'grade': g, 'budgets': [3*c+2*(1+b)
                       for c, b in zip(board['rail_price'], g)],
                       'faces_by_size': dict(sorted(counts.items()))})
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--turns', default='++', help='Signed laps around the target triangle')
    group.add_argument('--example', choices=['square'])
    group.add_argument('--stdin', action='store_true')
    parser.add_argument('--show', choices=('model', 'summary', 'input'), default='summary')
    args = parser.parse_args()
    try:
        data = json.load(sys.stdin) if args.stdin else square() if args.example else turns(args.turns)
        board = compile_board(data)
        report = {'input': data, 'model': board}
        if args.show == 'summary':
            report['summary'] = summary(board, parse(data)[0])
        print(json.dumps(report[args.show], indent=2))
    except (ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
