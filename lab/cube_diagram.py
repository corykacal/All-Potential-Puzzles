"""Compile a simplicial diagram to congruent boxes at the same integer budgets.

python -B lab/cube_diagram.py --example square | python -B lab/box_gate.py --stdin
python -B lab/fork_gap.py --show input | python -B lab/cube_diagram.py --stdin
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
import sys

if __package__:
    from .filtration import compile_board, square, turns
else:
    from filtration import compile_board, square, turns


def cubes(data):
    ref = compile_board(data)
    nodes = ref['controls']
    n, d = len(nodes), len(ref['max_grade'])
    side = 4*(1+max(ref['max_grade']))
    pairs = set(ref['allowed_pairs'])
    epsilon = Q(1, 8*side*(n+d))
    prices = [[1 if i == j else str(epsilon) for j in range(d)] for i in range(n+d)]
    boxes = []
    for i, item in enumerate(nodes):
        low = [Q(1, 2)+g for g in item['grade']]
        for k in range(n):
            neighbors = (min(i, k), max(i, k)) in pairs
            low.append((2 if k == i else int(neighbors))*(3*side//4))
        boxes.append([[str(v) for v in low], [str(v+side) for v in low]])
    return {'rail_price': ref['rail_price'], 'outer': [3*side]*(d+n),
            'prices': prices, 'boxes': boxes}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--example', choices=['square', 'double', 'cancel'], default='square')
    group.add_argument('--stdin', action='store_true')
    opt = parser.parse_args()
    source = json.load(sys.stdin) if opt.stdin else {
        'square': square, 'double': lambda: turns('++'), 'cancel': lambda: turns('+-')
    }[opt.example]()
    print(json.dumps(cubes(source), separators=(',', ':')))
