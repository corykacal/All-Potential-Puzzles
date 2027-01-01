"""Recover all possible rail prices from exact box readings, with witnesses.

python -B lab/rail_range.py 11 15 23 25 31 --at 3
python -B lab/rail_range.py 5 7 9 10 12 --allow-points --at 1/2
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json

if __package__:
    from .box_readings import learn, moments
    from .convex_words import simplex
else:
    from box_readings import learn, moments
    from convex_words import simplex


def solve(rows, objective):
    answer = simplex(rows, objective)
    if answer is None:
        raise ValueError("No box realization for these readings")
    return answer


def equations(k, data, free, masks):
    """Moment equations. The last variable in the empty-free block is the rail."""
    rows = []
    labels = [i for i in range(k) if not free >> i & 1]
    for i, j in combinations_with_replacement(labels, 2):
        pair = (1 << i) | (1 << j)
        coefs = [int(h & pair == pair) for h in masks]
        if not free:
            coefs.append(3 if i == j else 2)
        b = data.get((i, j, free), 0)
        if any(coefs) or b:
            rows.extend([(coefs, b), ([-t for t in coefs], -b)])
    return rows


def full_support(k, data, free, masks):
    rows = equations(k, data, free, masks)
    return maximal(rows, [(h, free) for h in masks])


def maximal(rows, labels):
    """Average feasible vectors until the unused coordinates are forced zeros."""
    weights = [Q(0)] * len(labels)
    n = 0
    while True:
        goal = [int(v == 0) for v in weights]
        x = solve(rows, goal)
        if not any(v and g for v, g in zip(x, goal)):
            break
        weights = [a+b for a, b in zip(weights, x)]
        n += 1
        if all(weights):
            break
    return {label: v/n for label, v in zip(labels, weights) if v}


def paths(all_bits, nodes):
    """One admissible prefix per reachable charged pattern, in level order."""
    def level(node):
        h, f = node
        return (2*h.bit_count()+f.bit_count(), h, f)

    result = {}
    for h, f in sorted(nodes, key=level, reverse=True):
        if h | f == all_bits:
            result[h, f] = ((h, f),)
            continue
        for (hp, fp), prefix in result.items():
            if h & hp == h and (h | f) & (hp | fp) == (h | f) and hp & (h | f) == hp:
                result[h, f] = prefix + ((h, f),)
                break
    return result


def positive_blocks(k, data, positive):
    """Prune impossible supports. Empty-free bands can always be bypassed."""
    all_bits = (1 << k)-1
    blocks = {}
    for f in sorted({f for i, j, f in data if f}):
        allowed = [i for i in range(k) if data.get((i, i, f), 0) > 0]
        top = h = sum(1 << i for i in allowed)
        masks = []
        while h:
            if all(data.get((i, j, f), 0) > 0
                   for i, j in combinations_with_replacement(allowed, 2)
                   if h >> i & 1 and h >> j & 1):
                masks.append(h)
            h = (h-1) & top
        blocks[f] = masks
    while True:
        weights = {}
        for f, masks in blocks.items():
            weights.update(full_support(k, data, f, masks))
        if not positive:
            return weights, list(range(1, all_bits+1))
        usable = paths(all_bits, weights)
        if len(usable) == len(weights):
            return weights, sorted({all_bits} | {h for h, f in usable})
        blocks = {f: [h for h in masks if (h, f) in usable] for f, masks in blocks.items()}


def construct(k, weights, positive):
    """Allocate one chain per supported node, with a free tail of length one."""
    prefixes = (paths((1 << k)-1, weights) if positive else
                {node: (node,) for node in weights})
    if len(prefixes) != len(weights):
        raise AssertionError("Unreachable threshold pattern")
    copies = Counter(node for chain in prefixes.values() for node in chain)
    boxes = [[] for _ in range(k)]
    for chain in prefixes.values():
        for i in range(k):
            lo = hi = Q(0)
            for h, f in chain:
                width = weights[h, f]/(2*copies[h, f])
                if h >> i & 1:
                    lo += width
                if (h | f) >> i & 1:
                    hi += width
            if chain[-1][0] >> i & 1:
                hi += 1
            boxes[i].append((lo, hi))
    return boxes


@dataclass
class RailRange:
    low: Q
    high: Q
    left: bool
    right: bool
    k: int
    positive: bool
    weights: dict
    masks: list
    rows: list

    def __str__(self):
        return ('[' if self.left else '(')+f'{self.low}, {self.high}'+(']' if self.right else ')')

    def bands(self, price, largest=False):
        """One decomposition, optionally positive on every possible pattern."""
        p = Q(price)
        if (p < self.low or p > self.high or (p == self.low and not self.left)
                or (p == self.high and not self.right)):
            raise ValueError("Price outside "+str(self))
        rows = [(a[:-1], b-p*a[-1]) for a, b in self.rows]
        if largest:
            return self.weights | maximal(rows, [(h, 0) for h in self.masks])
        x = solve(rows, [0]*len(self.masks))
        return self.weights | {(h, 0): v for h, v in zip(self.masks, x) if v}

    def realize(self, price):
        return construct(self.k, self.bands(price), self.positive)


def infer(k, measure, positive=True):
    """Use the sharp probe set. Openings are disjoint and exclude reset."""
    data = moments(*learn(k, 0, measure))
    if any(v < 0 for v in data.values()):
        raise ValueError("Negative threshold moment")
    weights, masks = positive_blocks(k, data, positive)
    rows = equations(k, data, 0, masks)
    low, high = (solve(rows, [0]*len(masks)+[sign])[-1] for sign in (-1, 1))

    # Total high mass for each label, and total high/low mass per pair.
    def m(i, j, f):
        return data.get((i, j, f), Q(0))

    limits = []
    for i, j in combinations_with_replacement(range(k), 2):
        if i == j:
            limits.append(sum((m(i, i, f) for f in range(1 << k)), Q(0))/3)
        else:
            gap = sum((m(i, i, f)+m(j, j, f)-2*m(i, j, f) for f in range(1 << k)
                       if not (f >> i & 1 or f >> j & 1)), Q(0))
            limits.append(gap/2)
    strict = min(limits)
    if high <= 0 or low >= strict:
        raise ValueError("Every realization loses separation or the reset clearance")
    return RailRange(low, min(high, strict), low > 0, high < strict,
                     k, positive, weights, masks, rows)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('prices', type=Q, nargs=5, help='A B ABA BAB ABABA in order')
    parser.add_argument('--at', type=Q, help='Construct a witness with this rail price')
    parser.add_argument('--allow-points', action='store_true', help='Permit zero interval widths')
    args = parser.parse_args()
    readings = dict(zip(('A', 'B', 'ABA', 'BAB', 'ABABA'), args.prices))
    try:
        result = infer(2, lambda w: readings[''.join('AB'[i] for i in w)], not args.allow_points)
        report = {'rail': str(result)}
        if args.at is not None:
            report.update(price=args.at, unit_price_boxes=result.realize(args.at))
        print(json.dumps(report, default=str))
    except ValueError as err:
        parser.error(str(err))
