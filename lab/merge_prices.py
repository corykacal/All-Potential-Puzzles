"""Find the fewest physical travel budgets realizing specified component mergers.

python -B lab/merge_prices.py 3
python -B lab/merge_prices.py 3 --show diagram | python -B lab/filtration.py --stdin
The exact solver enumerates linear extensions. Use small instances.
"""
import argparse
from functools import lru_cache
from itertools import product
import json
import sys

if __package__:
    from .filtration import below, compile_board
else:
    from filtration import below, compile_board


def standard(n):
    if n < 3:
        raise ValueError('The standard example uses n >= 3.')
    # Row zero distinguishes the hub and all n leaves. A_i merges just
    # leaf i into the hub. B_i merges every leaf except i.
    index = list(range(n+1))
    rows = [index]
    rows += [[0 if x == i else x for x in index] for i in range(1, n+1)]
    rows += [[x if x == i else 0 for x in index] for i in range(1, n+1)]
    return {'partitions': rows, 'required': [[1+i, 1+n+j] for i, j in
            product(range(n), repeat=2) if i != j]}


def refines(before, after):
    mapping = {}
    return all(mapping.setdefault(a, b) == b for a, b in zip(before, after))


def linear_orders(parents):
    def extend(prefix, chosen):
        if len(prefix) == len(parents):
            yield prefix
        for i, deps in enumerate(parents):
            if i not in chosen and deps <= chosen:
                yield from extend(prefix+(i,), chosen | {i})
    return extend((), set())


def prices(data):
    rows = data['partitions']
    if (not rows or not rows[0] or len(set(rows[0])) != len(rows[0])
            or any(len(row) != len(rows[0]) for row in rows)):
        raise ValueError('Use nonempty equal-length rows with all probes separate at row 0.')
    n = len(rows)
    parents = [set()] + [{0} for _ in rows[1:]]
    for i, j in data.get('required', []):
        if not (0 <= i < n and 0 <= j < n) or not refines(rows[i], rows[j]):
            raise ValueError('A required comparison splits a merged pair or has an invalid row.')
        if i != j:
            parents[j].add(i)
    forbidden = [(i, j) for i, j in product(range(n), repeat=2)
                 if not refines(rows[i], rows[j])]
    covers = {}
    for order in linear_orders(parents):
        rank = [0]*n
        for r, i in enumerate(order):
            rank[i] = r
        mask = sum(1 << k for k, (i, j) in enumerate(forbidden) if rank[i] > rank[j])
        covers.setdefault(mask, rank)
    if not covers:
        raise ValueError('The required order has a cycle.')
    if not forbidden:
        return [[r] for r in next(iter(covers.values()))]
    # A strictly larger reversal set can replace a smaller one.
    masks = []
    for m in sorted(covers, key=int.bit_count, reverse=True):
        if not any(m & prev == m for prev in masks):
            masks.append(m)
    options = [[m for m in masks if m >> k & 1] for k in range(len(forbidden))]

    @lru_cache(None)
    def solve(need):
        if not need:
            return ()
        branch = min((opts for k, opts in enumerate(options) if need >> k & 1), key=len)
        return min(((m,) + solve(need & ~m) for m in branch), key=len)

    answer = solve((1 << len(forbidden))-1)
    return [list(row) for row in zip(*(covers[m] for m in answer))]


def diagram(data, thresholds):
    rows = data['partitions']
    # Number the blocks by first occurrence in each partition.
    classes = []
    for row in rows:
        ids = {}
        classes.append([ids.setdefault(x, len(ids)) for x in row])
    levels = [[g, [[k] for k in range(max(row)+1)]] for g, row in zip(thresholds, classes)]
    arrows = []
    for i, g in enumerate(thresholds):
        for j, h in enumerate(thresholds):
            if i != j and below(g, h):
                if not refines(classes[i], classes[j]):
                    raise ValueError('A threshold comparison splits a pair.')
                m = dict(zip(classes[i], classes[j]))
                arrows.append([g, h, [m[k] for k in range(len(m))]])
    return {'levels': levels, 'arrows': arrows}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', nargs='?', type=int, default=3)
    parser.add_argument('--stdin', action='store_true', help='Read partitions and required arcs as JSON')
    parser.add_argument('--show', choices=['input', 'prices', 'diagram', 'model'], default='prices')
    args = parser.parse_args()
    try:
        data = json.load(sys.stdin) if args.stdin else standard(args.n)
        if args.show == 'input':
            result = data
        else:
            ranks = prices(data)
            result = {'axes': len(ranks[0]), 'grades': ranks}
            if args.show in ('diagram', 'model'):
                result = diagram(data, ranks)
                if args.show == 'model':
                    result = compile_board(result)
        print(json.dumps(result, indent=2))
    except (TypeError, KeyError, ValueError) as error:
        parser.error(str(error))
