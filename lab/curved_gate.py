"""A curved two-slider gate and its rational pairwise replacements.

Use --steps N for N adjacent segments or --knots 1/4 1/3 1/2 to put
breakpoints at required readings. Prices below are one-way handle prices.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
import json

START, END = F(1, 4), F(1, 2)
P = 2


def point(t):
    return t, (1-t)**2


def prices(t):
    x, y = point(t)
    return 2*x+y, x+2*y


def totals(t):
    return tuple(3*P+2*p for p in prices(t))


def uniform(n):
    if type(n) is not int or n < 1:
        raise ValueError('Use a positive number of segments.')
    return [START+(END-START)*i/n for i in range(n+1)]


def board(knots):
    ts = list(map(F, knots))
    if len(ts) < 2 or sorted(set(ts)) != ts or ts[0] != START or ts[-1] != END:
        raise ValueError('Use distinct increasing knots from 1/4 to 1/2 inclusive.')
    width = max(b-a for a, b in zip(ts, ts[1:]))
    return {'rail': [0, 3], 'gate_open_interval': [1, 2], 'rail_price': [P, P],
            'controls': [{'t': t, 'prices': prices(t)} for t in ts],
            'allowed_pairs': [(i, i+1) for i in range(len(ts)-1)],
            'max_total_overcharge': [width**2/2, width**2],
            'rule': 'Nonnegative controls. Inside the open gate use unit mass on a '
                    'single control or adjacent pair. Else use total mass at most one.',
            'endpoints': 'Move rail from 0 to 3 with controls at zero at both ends.'}


def lift(model, t):
    for i, (a, b) in enumerate(zip(model['controls'], model['controls'][1:])):
        if a['t'] <= t <= b['t']:
            k = (t-a['t'])/(b['t']-a['t'])
            return {j: w for j, w in ((i, 1-k), (i+1, k)) if w}
    raise ValueError('Point is off the arc.')


def cost(model, t):
    weights = lift(model, t)
    return tuple(3*p+2*sum(w*model['controls'][i]['prices'][j] for i, w in weights.items())
                 for j, p in enumerate(model['rail_price']))


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--steps', type=int, default=4)
    group.add_argument('--knots', nargs='+', type=F)
    cli.add_argument('--at', type=F)
    args = cli.parse_args()
    model = board(args.knots or uniform(args.steps))
    if args.at is not None:
        model['example'] = {'t': args.at, 'weights': lift(model, args.at),
                            'original': totals(args.at), 'replacement': cost(model, args.at)}
    print(json.dumps(model, default=str, indent=2))
