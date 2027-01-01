"""Full-dimensional box games hiding the same long return in fewer handles."""
from argparse import ArgumentParser
from math import comb
import json


def chains(n):
    """Partition the n-cube into inclusion chains symmetric about rank n/2."""
    if not n:
        yield (0,)
        return
    bit = 1 << (n-1)
    for chain in chains(n-1):
        yield (*chain, chain[-1] | bit)
        if len(chain) > 1:
            yield tuple(m | bit for m in chain[:-1])


def twins(labels):
    """Zero-based labels, with shared tag and anchor 0. Use unit prices."""
    if labels < 3:
        raise ValueError('At least three labels are needed')
    s = 2*((labels-1)//2)
    games = [[[(2*i+1, 2*i+2)] for i in range(labels)] for _ in range(2)]
    for chain in chains(s):
        for parity, boxes in enumerate(games):
            levels = [mask for mask in reversed(chain) if mask.bit_count() % 2 == parity]
            top = 1+len(levels)
            boxes[0].append((top, top+1))
            for i in range(1, labels):
                count = sum((mask >> (i-1)) & 1 for mask in levels) if i <= s else len(levels)
                boxes[i].append((0, 1+count))
    return games[0], games[1], (0, *range(1, s+1), 1, 0)


def price(word, boxes):
    """Compute the minimum travel by successive interval projections."""
    point, total = [0]*len(boxes[0]), len(word)+2
    for x in word:
        for j, (a, b) in enumerate(boxes[x]):
            at = min(b, max(a, point[j]))
            total += abs(at-point[j])
            point[j] = at
    return total+sum(point)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('labels', type=int, nargs='?', default=5)
    cli.add_argument('--show', choices=('summary', 'windows'), default='summary')
    args = cli.parse_args()
    if args.labels < 3:
        cli.error('At least three labels are needed')
    s = 2*((args.labels-1)//2)
    hidden = comb(s, s//2)
    even = 5*s+5+2*hidden+(1 << (s+1))
    result = dict(hidden_per_gate=hidden, total_per_gate=hidden+1, shortest=s+3, costs=[even, even+2])
    if args.show == 'windows':
        a, b, witness = twins(args.labels)
        result.update(first=a, second=b, witness=witness)
    print(json.dumps(result))
