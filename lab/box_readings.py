"""Learn all word costs of disjoint rectangular crossings from a sharp test set.

python -B lab/box_readings.py 4
python -B lab/box_readings.py 3 --show probes
python -B lab/box_readings.py 5 --show puzzle

Use nonnegative integer or Fraction coordinates. A word is a tuple of zero-based
gate labels, has odd length, and has no two consecutive equal letters.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json


def count(k):
    if k < 1:
        raise ValueError('At least one crossing is needed')
    return k*(k+3)*(1 << k)//8


def horizon(k):
    return 1 if k == 1 else max(5, k+1+k % 2)


def terms(word):
    """Only pairs with neither endpoint repeated strictly inside contribute."""
    for i, a in enumerate(word):
        mask = 0
        for j in range(i+1, len(word)):
            b = word[j]
            if not mask >> b & 1:
                yield min(a, b), max(a, b), mask
            mask |= 1 << b
            if a == b:
                break


def predict(word, rail, single, interaction):
    return ((len(word)+2)*rail + sum(single[i] for i in word)
            - sum(interaction[t] for t in terms(word)))


def learn(k, rail, measure):
    """Recover one meter's table. Use zero here and in predict for unknown rail."""
    if k < 1 or rail < 0:
        raise ValueError('Supply a nonnegative accounting rate and at least one gate')
    letters = range(k)
    single = [Q(measure((i,)))-3*rail for i in letters]
    interaction = {}

    @lru_cache(None)
    def saving(w):
        return sum(single[i] for i in w)+(len(w)+2)*rail-Q(measure(w))

    for a, b in combinations(letters, 2):
        interaction[a, b, 0] = (2*saving((a, b, a))+saving((b, a, b))
                                 - saving((a, b, a, b, a)))/2
    for m in range(1, k):
        for subset in combinations(letters, m):
            rest = [i for i in letters if i not in subset]
            inside = subset if m % 2 else subset+subset[:1]
            mask = sum(1 << i for i in subset)
            for a, b in combinations_with_replacement(rest, 2):
                w = (a, *inside, b)
                key = a, b, mask
                interaction[key] = saving(w) - sum(interaction[t] for t in terms(w) if t != key)
    saving.cache_clear()
    return single, interaction


def moments(single, interactions):
    """Subset inversion for exact neutral sets, including singleton diagonals."""
    n = len(single)
    result = {}
    for i in range(n):
        for j in range(i, n):
            excluded = (1 << i) | (1 << j)
            table = {s: (single[i] if i == j and s == 0 else interactions[i, j, s])
                     for s in range(1 << n) if not s & excluded}
            for k in range(n):
                if not excluded >> k & 1:
                    for s in table:
                        if not s >> k & 1:
                            table[s] -= table[s | (1 << k)]
            for s, value in table.items():
                if value:
                    result[i, j, s] = value
    return result


def travel(word, boxes, rail=1, weights=None):
    """Project to each interval, then return to zero. No fitted coefficients."""
    current = [0]*len(boxes[0])
    prices = [1]*len(current) if weights is None else weights
    result = rail*(len(word)+2)
    for letter in word:
        for j, (lo, hi) in enumerate(boxes[letter]):
            nxt = min(hi, max(lo, current[j]))
            result += prices[j]*abs(nxt-current[j])
            current[j] = nxt
    return result+sum(p*x for p, x in zip(prices, current, strict=True))


def twins(k, cubes=False):
    """Separated full-dimensional boxes. First disagreement attains the bound."""
    if k < 2:
        raise ValueError('Two or more labels needed for the comparison')
    games = [[[(2*i+1, 2*i+2)] for i in range(k)] for _ in range(2)]
    if k == 2:
        high, low = (2, 3), (0, 1)
        games[0][0] += [high, low, (1, 2)]
        games[0][1] += [low, high, (1, 2)]
        games[1][0] += [(3, 4), (0, 4), (0, 4)]
        games[1][1] += [(0, 4), (3, 4), (0, 4)]
        if cubes:
            for i in range(2):
                games[0][i] += [(0, 1)]*3
                games[1][i][1:] = [(1, 2) if i == j else (0, 1) for j in (0, 1) for _ in range(3)]
        return games[0], games[1], (0, 1, 0, 1, 0)
    for mask in range(1 << (k-1)):
        if cubes:
            # Both mechanisms charge a visit to any non-low label.
            # Only the selected parity has the second threshold.
            for parity, boxes in enumerate(games):
                h = 2 if mask.bit_count() % 2 == parity else 1
                boxes[0].append((h, h+1))
                for i in range(1, k):
                    x = 0 if mask >> (i-1) & 1 else 1
                    boxes[i].append((x, x+1))
            continue
        target = games[mask.bit_count() % 2]
        target[0].append((3, 4))
        for i in range(1, k):
            target[i].append((0, 1) if mask >> (i-1) & 1 else (0, 4))
    w = (0, *range(1, k), *((1,) if k % 2 else ()), 0)
    return games[0], games[1], w


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('labels', type=int)
    cli.add_argument('--cubes', action='store_true', help='Use congruent unit openings')
    cli.add_argument('--show', choices=['summary', 'probes', 'puzzle'], default='summary')
    args = cli.parse_args()
    k = args.labels
    if k < 2:
        cli.error('The puzzle compares at least two openings.')
    if args.show == 'summary':
        print(json.dumps({'labels': k, 'shortest_worst_case': horizon(k),
                          'minimum_probe_count': count(k)}))
    else:
        left, right, witness = twins(k, args.cubes)
        if args.show == 'puzzle':
            print(json.dumps({'first': left, 'second': right, 'witness': witness,
                              'costs': [travel(witness, game) for game in (left, right)]}))
        else:
            def report(w):
                a, b = travel(w, left), travel(w, right)
                print(json.dumps({'word': w, 'first': a, 'second': b}))
                return a
            learn(k, 1, report)
