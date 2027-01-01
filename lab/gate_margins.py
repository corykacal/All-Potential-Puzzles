"""Sufficient error margins for the ideal travel gate (exact fractions).

python -B lab/filtration.py --turns ++ --show model | python -B lab/gate_margins.py
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
import sys


def assess(board, grade, sigma, delta, rho, epsilon):
    """Check all error choices inside the uniform bounds, no hardware assumptions."""
    s, d, r, e = map(Q, (sigma, delta, rho, epsilon))
    if not (0 <= s < 1 and d >= 0 and 0 <= r < 1 and e >= r):
        raise ValueError('Require 0<=sigma,rho<1 and delta>=0 and epsilon>=rho.')
    nodes = board['controls']
    p = board['rail_price']
    if not nodes or len(grade) != len(p) or any(type(x) is not int or x < 0 for x in grade):
        raise ValueError('Give a nonnegative integer threshold for each resource.')
    L = 1-s
    count = len(nodes)
    # A handle with no forbidden partner needs no suppression.
    degree = [0]*count
    for i, j in board['allowed_pairs']:
        degree[i] += 1
        degree[j] += 1
    tau = [d if x < count-1 else Q(0) for x in degree]
    large = L - sum(tau)
    rail = []
    floors = []
    for j, b in enumerate(grade):
        A = 1+b+e
        values = [x['grade'][j] for x in nodes]
        rail.append(p[j]+L*(1+min(values)-r)-A)
        if max(values) > b:
            correction = sum(max(0, 1+b-g)*t for t, g in zip(tau, values))
            floors.append((2+b-r)*L - correction - A)
    return {'grade': grade, 'large_coordinate_margin': large, 'best_rail_margin': max(rail),
            'active_price_margins': floors,
            'certified': min([large, max(rail), *floors]) > 0}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--sigma', default='1/25')
    parser.add_argument('--delta', default='1/20')
    parser.add_argument('--rho', default='1/50')
    parser.add_argument('--epsilon', default='3/100')
    args = parser.parse_args()
    model = json.load(sys.stdin)
    grades = sorted({tuple(c['grade']) for c in model['controls']})
    print(json.dumps([assess(model, g, args.sigma, args.delta, args.rho, args.epsilon)
                      for g in grades], default=str, indent=2))
