"""Exact gate conversion for small rational polytopes. See research/gates/gate_roundtrip.md.

python -B lab/poly_gate.py --show input | python -B lab/poly_gate.py --stdin --show model
python -B lab/poly_gate.py --budget 16 16 --setting 1/2 1/2

Each cell contains rows [a1,...,ad,b] meaning a.z <= b, implicitly intersected
with 0 <= z <= outer. Use integers or strings such as "2/7" for exact data.
prices[i][j] charges original handle i in resource j. Enumeration is exponential.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
import sys


def segment():
    return {'outer': [1, 1], 'rail_price': [4, 4], 'prices': [[3, 1], [1, 3]],
            'cells': [[[1, 1, 1], [-1, -1, -1]]]}


def vector(row, n=None, signed=False, positive=False):
    if (not isinstance(row, (list, tuple)) or not row or n is not None and len(row) != n
            or any(type(x) not in (int, str, Q) for x in row)):
        raise ValueError('Use exact vectors of the required size.')
    v = tuple(map(Q, row))
    if not signed and min(v) < 0 or positive and min(v) <= 0:
        raise ValueError('Use nonnegative coordinates and strictly positive prices.')
    return v


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def combine(weights, rows):
    return tuple(dot(weights, col) for col in zip(*rows))


def slack(row, x):
    return row[-1]-dot(row[:-1], x)


def solve(rows, n):
    """Unique solution to a consistent full column rank system, else None."""
    matrix = [list(map(Q, row)) for row in rows]
    for i in range(n):
        k = next((r for r in range(i, len(matrix)) if matrix[r][i]), None)
        if k is None:
            return None
        matrix[i], matrix[k] = matrix[k], matrix[i]
        matrix[i] = [v/matrix[i][i] for v in matrix[i]]
        for j, row in enumerate(matrix):
            if i != j and row[i]:
                matrix[j] = [a-row[i]*b for a, b in zip(row, matrix[i])]
    if any(row[-1] for row in matrix[n:]):
        return None
    return tuple(row[-1] for row in matrix[:n])


def vertices(rows, d):
    """A vertex has d independent active normals, even in a proper affine flat."""
    rows = tuple(dict.fromkeys(rows))
    result = set()
    for active in combinations(rows, d):
        x = solve(active, d)
        if x is not None and all(slack(r, x) >= 0 for r in rows):
            result.add(x)
    return sorted(result)


def bounds(outer):
    return [tuple(Q(sign*int(i == j)) for j in range(len(outer)))+(u if sign > 0 else Q(0),)
            for i, u in enumerate(outer) for sign in (-1, 1)]


def compile_board(data):
    outer = vector(data['outer'])
    rail = vector(data['rail_price'], positive=True)
    d = len(outer)
    prices = [vector(r, len(rail), positive=True) for r in data['prices']]
    if len(prices) != d:
        raise ValueError('Supply a price row for each original handle.')
    cells = [[vector(row, d+1, signed=True) for row in cell] for cell in data['cells']]
    if any(all(row[-1] >= 0 for row in cell) for cell in cells):
        raise ValueError('Every cell must exclude the origin.')
    controls = []

    def visit(face, rows, start):
        for i in range(start, len(cells)):
            child = face+(i,)
            constraints = rows+cells[i]
            points = vertices(constraints, d)
            if points:
                controls.extend({'face': child, 'vertex': v, 'prices': combine(v, prices)}
                                for v in points)
                visit(child, constraints, i+1)

    visit((), bounds(outer), 0)
    if not controls:
        raise ValueError('The union of cells is empty.')
    controls.sort(key=lambda c: (len(c['face']), c['face'], c['vertex']))
    tags = [frozenset(c['face']) for c in controls]
    pairs = [(i, j) for i, j in combinations(range(len(controls)), 2) if tags[i] <= tags[j]]
    floor = tuple(map(min, zip(*(v['prices'] for v in controls))))
    return {'source': {'outer': outer, 'rail_price': rail, 'prices': prices, 'cells': cells},
            'rail': [0, 3], 'gate_open_interval': [1, 2], 'rail_price': rail,
            'controls': controls, 'allowed_pairs': pairs, 'minimum': floor,
            'strict_cutoffs': tuple(5*p+2*m for p, m in zip(rail, floor)),
            'rule': 'Nonnegative weights with sum at most one. In the open gate '
                    'require sum one and pairwise allowed positive controls.',
            'endpoints': 'Rail 0 to 3 with all controls down at both ends.'}


def to_poly(board, weights):
    controls = board['controls']
    y = vector(weights, len(controls))
    ids = [i for i, w in enumerate(y) if w]
    if sum(y) != 1 or not set(combinations(ids, 2)) <= set(board['allowed_pairs']):
        raise ValueError('Use unit mass on comparable cell labels.')
    return combine(y, [c['vertex'] for c in controls])


def support(board, tag, point):
    """Fix a deterministic convex representation for each subdivision vertex."""
    controls = board['controls']
    ids = [i for i, c in enumerate(controls) if c['face'] == tag]
    for size in range(1, min(len(ids), len(point)+1)+1):
        for chosen in combinations(ids, size):
            cols = [controls[i]['vertex']+(1,) for i in chosen]
            weights = solve(zip(*cols, point+(1,)), size)
            if weights is not None and min(weights) >= 0:
                return list(zip(chosen, weights))
    raise AssertionError('Missing convex representation.')


def to_chain(board, point):
    """Continuous section from barycentric subdivision of the hyperplane arrangement."""
    src = board['source']
    cells = src['cells']
    d = len(src['outer'])
    x = vector(point, d)
    cuts = bounds(src['outer'])
    if any(slack(r, x) < 0 for r in cuts) or not any(
            all(slack(r, x) >= 0 for r in cell) for cell in cells):
        raise ValueError('Outside the gate.')
    # Closed arrangement face whose relative interior contains x.
    rows = []
    for row in cuts+[r for cell in cells for r in cell]:
        s = slack(row, x)
        if s >= 0:
            rows.append(row)
        if s <= 0:
            rows.append(tuple(-q for q in row))
    points = vertices(rows, d)
    y = [Q(0)]*len(board['controls'])
    remaining = Q(1)
    while remaining:
        center = tuple(sum(v)/len(points) for v in zip(*points))
        tag = tuple(i for i, cell in enumerate(cells) if all(slack(r, center) >= 0 for r in cell))
        # Move radially from the face center through x to its first boundary.
        t = min([Q(1)]+[slack(r, x)/slack(r, center) for r in rows if slack(r, center) > 0])
        for i, w in support(board, tag, center):
            y[i] += remaining*t*w
        remaining *= 1-t
        if remaining:
            x = tuple((a-t*b)/(1-t) for a, b in zip(x, center))
            tight = [r for r in rows if slack(r, x) == 0]
            points = [v for v in points if all(slack(r, v) == 0 for r in tight)]
    return tuple(y)


def at_budget(board, budget):
    """Recompute clipped nerve faces. Testing vertices separately is insufficient."""
    src = board['source']
    d = len(src['outer'])
    rail = board['rail_price']
    total = vector(budget, len(rail))
    cap = tuple((b-3*p)/2 for b, p in zip(total, rail))
    rows = bounds(src['outer'])+list(zip(*src['prices'], cap))
    feasible = []
    for tag in dict.fromkeys(c['face'] for c in board['controls']):
        poly = rows+[r for i in tag for r in src['cells'][i]]
        points = vertices(poly, d)
        if points:
            feasible.append({'face': tag, 'witness': points[0]})
    return {'budget': total, 'cap': cap, 'feasible': feasible,
            'in_path_window': any(b < c for b, c in zip(total, board['strict_cutoffs']))}


def encode(x):
    if isinstance(x, Q):
        return x.numerator if x.denominator == 1 else str(x)
    raise TypeError(type(x).__name__)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stdin', action='store_true')
    p.add_argument('--show', choices=['input', 'model', 'summary'])
    p.add_argument('--budget', nargs='+')
    maps = p.add_mutually_exclusive_group()
    maps.add_argument('--setting', nargs='+')
    maps.add_argument('--weights', nargs='+')
    args = p.parse_args()
    try:
        data = json.load(sys.stdin) if args.stdin else segment()
        board = compile_board(data)
        if args.show in ('input', 'model'):
            if args.budget or args.setting or args.weights:
                p.error('Use summary mode for budget and setting queries.')
            result = data if args.show == 'input' else board
        else:
            result = {'controls': len(board['controls']), 'pairs': len(board['allowed_pairs']),
                      'minimum': board['minimum'], 'strict_cutoffs': board['strict_cutoffs']}
            if args.budget:
                result.update(at_budget(board, args.budget))
            if args.setting or args.weights:
                y = to_chain(board, args.setting) if args.setting else vector(args.weights)
                x = to_poly(board, y)
                costs = combine(x, board['source']['prices'])
                result.update(setting=x, weights=y, prices=costs)
                if args.budget:
                    result['affordable'] = all(c <= b for c, b in zip(costs, result['cap']))
    except (ValueError, TypeError, KeyError, ZeroDivisionError) as exc:
        p.error(str(exc))
    print(json.dumps(result, default=encode, indent=2))
