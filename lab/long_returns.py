"""Two-window gate with programmable minimum travel over longer returns.

Prices and coordinates are exact. The rail costs one per unit. The right
wall's left boundary is x = 1 + g(y), recorded as pairs [y, g(y)].
"""
import argparse
from fractions import Fraction as F
import json


def delay(n, early):
    """One of two pentagons that first separate at a word of length 2*n+1."""
    if type(n) is not int or n < 1:
        raise ValueError('Use a positive integer delay.')
    s = F(1, 2) if early else F(3, 4)
    final = 2-F(1, 2*n+1)
    return [(F(0), F(2)), (s, final), (F(1), final)]


def profile(margins, compact=False):
    """Realize successive increments of C, repeating the final one forever."""
    d = list(map(F, margins))
    if not d or d[-1] <= 0 or any(a < b for a, b in zip(d, d[1:])):
        raise ValueError('Supply positive nonincreasing increments.')
    y = F(0)
    points = []
    needed = 0
    for i, (a, b) in enumerate(zip(d, d[1:]), 1):
        if a > b:
            # Retain the last maximal run covering the first uncovered trial.
            if not compact or i > needed:
                points.append((y, a))
                needed = i+1
            y += i*(a-b)
    points.append((y, d[-1]))
    points.append((y+1, d[-1]))
    return points


def gate(points):
    """Half-space cells for the poly_gate compiler. Each row means ax+by<=c."""
    height, width = points[-1][0], 2+points[0][1]
    low = [[-1, 0, F(-1, 2)], [1, 0, 1]]
    high = []
    for (u, a), (v, b) in zip(points, points[1:]):
        slope = (b-a)/(v-u)
        high.append([-1, slope, slope*u-1-a])
    return {'outer': [width, height], 'rail_price': [1],
            'prices': [[1], [1]], 'cells': [low, high]}


def optimal(points, visits):
    """Least successful travel for each of the two reduced words with visits B's."""
    if type(visits) is not int or visits < 1:
        raise ValueError('Use a positive number of visits to B.')
    value, y, gap = min((y+visits*g, y, g) for y, g in points)
    cost = 2*visits+3+2*value
    return {'B_visits': visits, 'B_first_length': 2*visits-1,
            'B_first_cost': cost, 'A_first_length': 2*visits+1,
            'A_first_cost': cost+2, 'A': [1, y], 'B': [1+gap, y]}


def encode(value):
    if isinstance(value, F):
        return value.numerator if value.denominator == 1 else str(value)
    raise TypeError(type(value).__name__)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    src = p.add_mutually_exclusive_group()
    src.add_argument('--delay', type=int, default=2)
    src.add_argument('--margins', type=F, nargs='+')
    p.add_argument('--late', action='store_true', help='Use the later bend of the delay example')
    p.add_argument('--compact', action='store_true', help='Minimize the list of optimal heights')
    p.add_argument('--visits', type=int)
    p.add_argument('--show', choices=('model', 'solution', 'wall'), default='solution')
    opt = p.parse_args()
    if opt.margins is not None and opt.late:
        p.error('--late applies to --delay only')
    if opt.margins is None and opt.compact:
        p.error('--compact applies to --margins only')
    points = (delay(opt.delay, not opt.late) if opt.margins is None
              else profile(opt.margins, opt.compact))
    r = opt.visits if opt.visits is not None else (
        len(opt.margins) if opt.margins is not None else opt.delay+1)
    if opt.show == 'model':
        out = gate(points)
    elif opt.show == 'wall':
        out = points
    else:
        out = optimal(points, r)
    print(json.dumps(out, default=encode, indent=2))
