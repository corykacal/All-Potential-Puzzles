"""Profiled sills for a transverse shuttle. Coordinates are in travel units.

Run with --pointed for the common reference variant. A row in a component
table is a collection of disjoint blocks of active landmark names.
"""
import argparse
from itertools import combinations_with_replacement, pairwise
import json

if __package__:
    from .fork_gap import cube, PLANE
else:
    from fork_gap import cube, PLANE


def synthesize(order, table):
    """Construct one vector profile for the proposed landmark order, or fail."""
    order = tuple(order)
    if not order or not table or len(set(order)) != len(order):
        raise ValueError('Supply distinct landmarks and a nonempty table.')
    d = len(next(iter(table)))
    if not d or any(len(g) != d or any(type(x) is not int or x < 0 for x in g)
                    for g in table):
        raise ValueError('Grades must be nonnegative integer vectors of equal length.')
    price = max(max(g) for g in table)+1
    positions = {name: i for i, name in enumerate(order)}
    rows = {}
    for g, blocks in table.items():
        row = rows[g] = {}
        for n, block in enumerate(blocks):
            if not block or any(x not in positions for x in block):
                raise ValueError('Blocks must contain known landmarks.')
            indices = [positions[x] for x in block]
            if any(x in row for x in block) or len(set(indices)) != len(indices):
                raise ValueError('Repeated landmark.')
            if max(indices)-min(indices)+1 != len(indices):
                raise ValueError('Block is not consecutive.')
            row.update((x, n) for x in block)

    threshold = {}
    for a, b in combinations_with_replacement(order, 2):
        active = {g for g, row in rows.items() if a in row and row[a] == row.get(b)}
        h = tuple(map(min, zip(*active))) if active else (price,)*d
        if any(g not in active and all(x <= y for x, y in zip(h, g)) for g in rows):
            raise ValueError('No single vector threshold for this pair.')
        threshold[a, b] = h

    heights = [threshold[order[0], order[0]]]
    for a, b in pairwise(order):
        heights.extend((threshold[a, b], threshold[b, b]))
    return {'landmarks': order, 'heights': heights, 'rail_price': price}


def fork(pointed=False):
    """Layout at all integer positions. Even positions name landmarks."""
    grades = PLANE if pointed else cube()
    wall = (29, 29) if pointed else (3, 3, 3)
    heights, landmarks = [], []
    for i, h, k in [('l', 'D', 'T'), ('r', 'T', 'E'), ('x', 'D', 'E')]:
        if heights:
            heights.append(wall)
        landmarks.extend([i+h, i, i+k])
        heights.extend([grades[i], grades[i+k], grades[i], grades[i+h], grades[i]])
    if pointed:
        landmarks.append('*')
        heights.extend([(12, 12), (2, 2)])
    return {'landmarks': landmarks, 'heights': heights, 'rail_price': wall[0]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pointed', action='store_true')
    args = parser.parse_args()
    model = fork(args.pointed)
    grades = PLANE if args.pointed else cube()
    base = 3*model['rail_price'] + len(model['heights'])-1
    model['budgets'] = {x: [base+2*b for b in g] for x, g in grades.items()}
    print(json.dumps(model, indent=2))
