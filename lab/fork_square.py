"""Read the two digits separately, using one frozen choice."""
from argparse import ArgumentParser
from itertools import product
import json

if __package__:
    from .filtration import below, compile_board
    from .fork_gap import PLANE, cube, mappings, states
else:
    from filtration import below, compile_board
    from fork_gap import PLANE, cube, mappings, states

PATTERNS = ('00', '01', '10', '11')


def collapse(s):
    return 'T' if s in ('T0', 'T1') else s


def generate(missing='00', request='11'):
    """Build a minimum-axis realization using unsigned outcomes only."""
    if missing not in PATTERNS or request not in PATTERNS:
        raise ValueError('Choose two binary digits.')
    wins = missing != request
    source = PLANE if wins else cube()
    grades = {s: tuple(4*k for k in g) for s, g in source.items() if s != 'T'}
    for i in (0, 1):
        grades['T'+str(i)] = tuple(4*k + int(j == i) for j, k in enumerate(source['T']))
    extra = {'lT': [w for w in PATTERNS if w != missing], 'rT': [request],
             'T0': ['0', '1'], 'T1': ['0', '1']}
    old = mappings()
    size = {s: len(states(collapse(s))) for s in grades}
    labels = {s: size[s]+len(extra.get(s, ())) for s in grades}
    levels = [[grades[s], [[k] for k in range(n)]] for s, n in labels.items()]
    arrows = []
    for s, t in product(grades, repeat=2):
        if s == t or not below(grades[s], grades[t]):
            continue
        if (collapse(s), collapse(t)) in old:
            image = old[collapse(s), collapse(t)].copy()
            for word in extra.get(s, ()):
                image.append(size[t]+int(word[int(t[1])]))
        else:
            if not wins or s not in ('x', 'xD', 'xE') or t not in extra:
                raise ValueError('Unexpected comparison')
            want = request if t in ('lT', 'rT') else request[int(t[1])]
            image = [size[t]+extra[t].index(want)] * labels[s]
        arrows.append([grades[s], grades[t], image])
    return grades, extra, {'levels': levels, 'arrows': arrows}


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--missing', choices=PATTERNS, default='00')
    p.add_argument('--request', choices=PATTERNS, default='11')
    p.add_argument('--show', choices=['challenge', 'input', 'model'], default='challenge')
    args = p.parse_args()
    grades, extra, data = generate(args.missing, args.request)
    board = compile_board(data)
    if args.show == 'challenge':
        out = {'left': extra['lT'], 'right': extra['rT'], 'axes': len(board['rail_price']),
               'controls': len(board['controls']), 'limits': {s: [3*p+2*(c+1)
               for p, c in zip(board['rail_price'], g)] for s, g in grades.items()}}
    else:
        out = data if args.show == 'input' else board
    print(json.dumps(out, indent=2))
