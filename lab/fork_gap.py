"""Generate the three-budget fork puzzle, or its two-budget pointed variant.

A row contains private branches and a marker that can be erased but cannot
change its name. A common reference solution is optional in this experiment.
"""
from argparse import ArgumentParser
from itertools import product
import json

if __package__:
    from .filtration import below, compile_board, summary
else:
    from filtration import below, compile_board, summary

BOTTOM = 'lxr'
TOP = {'D': 'lx', 'T': 'lr', 'E': 'xr'}
# Two independent prices, in half units. All extra comparisons go
# from x, xD or xE into T, lT or rT.
PLANE = {'l': (2, 14), 'x': (6, 6), 'r': (14, 2),
         'T': (20, 20), 'D': (8, 28), 'E': (28, 8),
         'lT': (12, 16), 'rT': (16, 12), 'lD': (4, 24),
         'rE': (24, 4), 'xD': (7, 10), 'xE': (10, 7)}


def cube():
    """The original order, with no extra comparisons."""
    points = {a: tuple(2*int(x == a) for x in BOTTOM) for a in BOTTOM}
    for t, pair in TOP.items():
        points[t] = tuple(2*int(x in pair) for x in BOTTOM)
        for a in pair:
            points[a+t] = tuple(int(x in pair)+int(x == a) for x in BOTTOM)
    return points


def states(x):
    if x in BOTTOM:
        return [(x, '')] + [(x, t) for t in TOP if x in TOP[t]]
    if x in TOP:
        return [(a, marker) for a in TOP[x] for marker in ('', x)]
    return [(x[0], marker) for marker in ('', x[1])]


def mappings():
    coords = cube()
    result = {}
    for x, y in product(coords, repeat=2):
        if below(coords[x], coords[y]):
            dst = states(y)
            result[x, y] = [dst.index(v if v in dst else (v[0], '')) for v in states(x)]
    return result


def instance(pointed=False):
    grades = PLANE if pointed else cube()
    old = mappings()
    levels, arrows = [], []
    for x, g in grades.items():
        levels.append([g, [[i] for i in range(len(states(x)) + int(pointed))]])
        for y, h in grades.items():
            if g == h or not below(g, h):
                continue
            nx, ny = len(states(x)), len(states(y))
            if (x, y) in old:
                image = old[x, y] + ([ny] if pointed else [])
            else:
                if not pointed:
                    raise ValueError('The unpointed construction needs exact comparisons')
                image = [ny]*(nx+1)
            arrows.append([g, h, image])
    return {'levels': levels, 'arrows': arrows}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--pointed', action='store_true', help='Add one common reference choice')
    parser.add_argument('--show', choices=['model', 'input', 'challenge'], default='challenge')
    args = parser.parse_args()
    data = instance(args.pointed)
    board = compile_board(data)
    if args.show == 'challenge':
        grades = PLANE if args.pointed else cube()
        names = {g: x for x, g in grades.items()}
        report = [{'stage': names[t['grade']], 'budgets': t['budgets'],
                   'groups': states(names[t['grade']]) + (['reference'] if args.pointed else [])}
                  for t in summary(board, grades.values())]
    else:
        report = data if args.show == 'input' else board
    print(json.dumps(report, indent=2))
