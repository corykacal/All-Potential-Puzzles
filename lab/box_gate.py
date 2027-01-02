"""Exact controller conversion for a union of boxes. See research/gates/gate_roundtrip.md.

python -B lab/box_gate.py --budget 77/2 39 --budget 39 39
python -B lab/box_gate.py --show input | python -B lab/box_gate.py --stdin --show model
python -B lab/box_gate.py --setting 7/3 3/2

Use integers or strings such as "5/6" for rational data. Matrix entry
prices[i][j] is resource j's charge per unit of travel of original handle i.
"""
import argparse
from fractions import Fraction
from itertools import combinations, pairwise
import json
import sys


def ring():
    """Four strips around a unit square hole."""
    return {'outer': [4, 4], 'rail_price': [7, 7], 'prices': [[2, 1], [1, 2]],
            'boxes': [[[1, 1], [4, 2]], [[3, 1], [4, 4]],
                      [[1, 3], [4, 4]], [[1, 1], [2, 4]]]}


def vector(row, n=None, positive=False):
    if (not isinstance(row, (tuple, list)) or not row or n is not None and len(row) != n
            or any(type(x) not in (int, str, Fraction) for x in row)):
        raise ValueError('Expected a vector of exact numbers of the indicated size.')
    values = tuple(map(Fraction, row))
    if min(values) < 0 or positive and min(values) == 0:
        raise ValueError('Prices must be positive and other quantities nonnegative.')
    return values


def below(x, y):
    return all(a <= b for a, b in zip(x, y, strict=True))


def combine(weights, rows):
    """Multiply a row vector by a matrix, with exact arithmetic."""
    return tuple(sum(x*y for x, y in zip(weights, col, strict=True)) for col in zip(*rows))


def compile_board(data):
    outer = vector(data['outer'])
    rail = vector(data['rail_price'], positive=True)
    costs = [vector(row, len(rail), True) for row in data['prices']]
    if len(costs) != len(outer) or not data['boxes']:
        raise ValueError('Supply a price row per original handle and at least one box.')
    boxes = []
    for lo, hi in data['boxes']:
        a, b = vector(lo, len(outer)), vector(hi, len(outer))
        if not any(a) or not below(a, b) or not below(b, outer):
            raise ValueError('Boxes must lie inside the outer box and exclude the origin.')
        boxes.append((a, b))

    controls = []

    def visit(face, lo, hi, start):
        for i in range(start, len(boxes)):
            a = tuple(map(max, lo, boxes[i][0]))
            b = tuple(map(min, hi, boxes[i][1]))
            if below(a, b):
                s = face+(i,)
                controls.append({'face': s, 'corner': a, 'prices': combine(a, costs)})
                visit(s, a, b, i+1)

    visit((), (0,)*len(outer), outer, 0)
    controls.sort(key=lambda v: (len(v['face']), v['face']))
    faces = [frozenset(v['face']) for v in controls]
    pairs = [(a, b) for a, b in combinations(range(len(faces)), 2) if faces[a] < faces[b]]
    floor = tuple(map(min, zip(*(v['prices'] for v in controls))))
    return {'source': {'outer': outer, 'prices': costs, 'boxes': boxes, 'rail_price': rail},
            'rail': [0, 3], 'gate_open_interval': [1, 2], 'rail_price': rail,
            'controls': controls, 'allowed_pairs': pairs, 'minimum': floor,
            'strict_cutoffs': tuple(5*p+2*m for p, m in zip(rail, floor)),
            'rule': 'Nonnegative controls with sum at most one. In the open gate '
                    'require sum one and pairwise allowed positive controls.',
            'endpoints': 'Rail 0 to 3 with all controls down at both ends.'}


def to_box(board, weights):
    """Project a valid chain setting to the original gate."""
    controls = board['controls']
    y = vector(weights, len(controls))
    support = [i for i, x in enumerate(y) if x]
    if sum(y) != 1 or not set(combinations(support, 2)) <= set(board['allowed_pairs']):
        raise ValueError('Expected unit mass on a chain of faces.')
    return combine(y, [c['corner'] for c in controls])


def to_chain(board, point):
    """Barycentric subdivision of the coordinate grid, evaluated only at point."""
    src = board['source']
    x = vector(point, len(src['outer']))
    boxes = src['boxes']
    if not any(below(a, x) and below(x, b) for a, b in boxes):
        raise ValueError('Setting is outside the union of boxes.')
    indices = {v['face']: i for i, v in enumerate(board['controls'])}
    weights = [Fraction(0)]*len(indices)
    coords = []
    for j, value in enumerate(x):
        knots = {u[j] for box in boxes for u in box}
        a = max(t for t in knots if t <= value)
        b = min(t for t in knots if value <= t)
        # Average of midpoint (for fraction w of the sweep) and nearer end.
        w = 0 if a == b else 2*min(value-a, b-value)/(b-a)
        coords.append((w, (a+b)/2, a if value-a <= b-value else b))
    cuts = {Fraction(0), Fraction(1)} | {w for w, _, _ in coords}
    for left, right in pairwise(sorted(cuts)):
        center = tuple(mid if left < w else end for w, mid, end in coords)
        face = tuple(i for i, (a, b) in enumerate(boxes) if below(a, center) and below(center, b))
        weights[indices[face]] += right-left
    return tuple(weights)


def at_budget(board, budget):
    """The nerve and order complex keep global face IDs under inclusion."""
    rail = board['rail_price']
    total = vector(budget, len(rail))
    cap = tuple((b-3*p)/2 for b, p in zip(total, rail))
    active = {i for i, v in enumerate(board['controls']) if below(v['prices'], cap)}
    return {'budget': total, 'cap': cap, 'in_path_window': not below(board['strict_cutoffs'], total),
            'active_ids': sorted(active),
            'nerve_faces': [board['controls'][i]['face'] for i in sorted(active)],
            'core_pairs': [(i, j) for i, j in board['allowed_pairs'] if i in active and j in active]}


def encode(q):
    if isinstance(q, Fraction):
        return q.numerator if q.denominator == 1 else str(q)
    raise TypeError(type(q).__name__)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stdin', action='store_true')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--show', choices=['input', 'model', 'summary'])
    options.add_argument('--budget', nargs='+', action='append', help='Total travel limits')
    options.add_argument('--setting', nargs='+', help='Box coordinates to convert')
    options.add_argument('--weights', nargs='+', help='Chain weights to convert')
    args = parser.parse_args()
    try:
        data = json.load(sys.stdin) if args.stdin else ring()
        board = compile_board(data)
        if args.show == 'input':
            result = data
        elif args.show == 'model':
            result = board
        elif args.setting:
            y = to_chain(board, args.setting)
            result = {'weights': y, 'returned_setting': to_box(board, y)}
        elif args.weights:
            z = to_box(board, args.weights)
            result = {'setting': z, 'returned_weights': to_chain(board, z)}
        else:
            totals = args.budget or sorted({tuple(3*p+2*c for p, c in
                                                  zip(board['rail_price'], v['prices']))
                                            for v in board['controls']})
            result = [at_budget(board, b) for b in totals]
    except (ValueError, TypeError, KeyError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, default=encode))
