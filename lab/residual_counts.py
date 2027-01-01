"""Compare anonymous scalar budget diagrams and generate hidden two-window games.

python -B lab/residual_counts.py 00 01
python -B lab/residual_counts.py 01010 01101 --show model
"""
from argparse import ArgumentParser
from collections import Counter, deque
from fractions import Fraction
import heapq
from itertools import product, zip_longest
import json


def exact(value):
    if type(value) not in (int, Fraction):
        raise TypeError('Use integral or rational machine prices.')
    return value


class Counts:
    """Use one accepting run per reduced word, irrespective of pose ties."""

    def __init__(self, machine):
        self.edges = {}
        self.starts = Counter()
        self.accept = set()
        letters = tuple(machine.alphabet)
        if not letters or len(set(letters)) != len(letters):
            raise ValueError('Supply distinct crossing names and at least one opening.')
        for a in letters:
            q, step = machine.step(machine.start, a)
            cost = exact(step) + exact(machine.finish(q))
            if cost <= 0:
                raise ValueError('Each first crossing must have positive price.')
            self.starts[cost, (q, a, True)] += 1

        pending = deque(s for cost, s in self.starts)
        seen = set(pending)
        while pending:
            s = pending.popleft()
            q, last, odd = s
            if odd:
                self.accept.add(s)
            row = Counter()
            for a in letters:
                if a == last:
                    continue
                t, step = machine.step(q, a)
                cost = exact(step) + exact(machine.finish(t)) - exact(machine.finish(q))
                if cost <= 0:
                    raise ValueError('The reset-adjusted increment must be positive.')
                dest = t, a, not odd
                row[cost, dest] += 1
                if dest not in seen:
                    pending.append(dest)
                    seen.add(dest)
            self.edges[s] = row

        degree = {s: max((w for w, dest in row), default=0) for s, row in self.edges.items()}
        self.denominator = sum(degree.values())
        self.numerator = (self.denominator + max(w for w, s in self.starts)
                          - min(degree[s] for s in self.accept))

    def births(self, limit):
        """Stream (first affordable price, number of new components) in order."""
        agenda, buckets = [], {}

        def schedule(cost, state, count):
            if cost > limit:
                return
            if cost not in buckets:
                heapq.heappush(agenda, cost)
                buckets[cost] = Counter()
            buckets[cost][state] += count

        for (cost, s), count in self.starts.items():
            schedule(cost, s, count)
        while agenda:
            cost = heapq.heappop(agenda)
            current = buckets.pop(cost)
            new = sum(count for s, count in current.items() if s in self.accept)
            if new:
                yield cost, new
            for s, count in current.items():
                for (weight, dest), mult in self.edges[s].items():
                    schedule(cost+weight, dest, mult*count)

    def cutoff(self, other):
        return max(self.numerator + other.denominator, other.numerator + self.denominator)

    def compare(self, other):
        """Return (first budget, births on left, births on right), or None if equal."""
        limit = self.cutoff(other)
        for a, b in zip_longest(self.births(limit), other.births(limit), fillvalue=(limit+1, 0)):
            if a[0] < b[0]:
                return a[0], a[1], 0
            if b[0] < a[0]:
                return b[0], 0, b[1]
            if a[1] != b[1]:
                return a[0], a[1], b[1]
        return None


def heights(bits):
    """Two lists of triangular window heights, one per expensive letter."""
    if not bits or set(bits) - set('01'):
        raise ValueError('Supply a nonempty string of zeros and ones.')
    a = [int(b) for b in bits]
    b = [1-x for x in a]
    return [[2+i-j for i, j in zip(row, row[1:]+[0])] for row in (a, b)]


class Hidden:
    """Compressed exact machine for the independent paired slider construction."""
    alphabet = range(2)
    start = (0, 0)

    def __init__(self, bits):
        self.heights = heights(bits)
        self.size = len(bits)

    def step(self, state, letter):
        x = state[letter]
        next_state = list(state)
        next_state[letter] = min(x+1, self.size)
        charge = 1 + 2*(self.size*(1+(x == 0)) + sum(self.heights[letter][x:]))
        return tuple(next_state), charge

    def finish(self, state):
        return 2

    def price(self, word):
        if (not word or any(a not in self.alphabet for a in word)
                or any(a == b for a, b in zip(word, word[1:]))):
            raise ValueError('Use alternating zeroes and ones.')
        state, cost = self.start, 0
        for a in word:
            state, step = self.step(state, a)
            cost += step
        return cost + self.finish(state)

    def model(self, fixed_kit=False):
        scale = 4 if fixed_kit else 1
        result = {
                'rail_price': scale, 'price_scale': scale, 'rail': [0, 3], 'gate_open_interval': [1, 2],
                'price_convention': 'Total variation. Reset all handles at zero.',
                'letters': [0, 1], 'rule': 'Use one common letter across modules in the gate.',
                'modules': [{'costly_letter': i, 'height': 4 if fixed_kit else h,
                             'x_price': h if fixed_kit else 1, 'y_price': j*h if fixed_kit else j}
                            for i, line in enumerate(self.heights)
                            for j, h in enumerate(line, 1)],
                'always': ['0 <= y <= height', '0 <= x <= 2 + height'],
                'costly_letter_in_gate': 'x + y >= 2 + height',
                'other_letter_in_gate': 'x <= 1'}
        if fixed_kit:
            result['extra_sliders'] = [
                {'costly_letter': i, 'price': 4*self.size-sum(line), 'always': [0, 3],
                 'costly_interval': [2, 3], 'other_interval': [0, 1]}
                for i, line in enumerate(self.heights)]
        return result

    def samples(self):
        """An exact finite grid for small instances. Size per opening is 6**q."""
        windows = []
        for letter in self.alphabet:
            choices = []
            for i, line in enumerate(self.heights):
                for h in line:
                    choices.append([(2+h, 0), (2, h)] if i == letter else [(0, 0), (1, 0), (1, h)])
            windows.append([tuple(v for point in row for v in point) for row in product(*choices)])
        weights = tuple(v for line in self.heights for j in range(1, self.size+1) for v in (1, j))
        return windows, weights, 1


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('first', nargs='?', default='00')
    parser.add_argument('second', nargs='?', default='01')
    parser.add_argument('--show', choices=['model', 'comparison'], default='comparison')
    parser.add_argument('--fixed-kit', action='store_true',
                        help='Output fixed geometry with interchangeable prices at four times the scale')
    args = parser.parse_args()
    try:
        left, right = Hidden(args.first), Hidden(args.second)
    except ValueError as error:
        parser.error(str(error))
    if args.show == 'model':
        report = [left.model(args.fixed_kit), right.model(args.fixed_kit)]
    else:
        if args.fixed_kit:
            parser.error('Use --fixed-kit together with --show model.')
        a, b = Counts(left), Counts(right)
        report = {'cutoff': a.cutoff(b), 'first_anonymous_difference': a.compare(b),
                  'prices_by_start': []}
        for n in range(1, 2*max(left.size, right.size)+4, 2):
            words = [tuple((i+j) % 2 for i in range(n)) for j in range(2)]
            report['prices_by_start'].append([n, [left.price(w) for w in words],
                                             [right.price(w) for w in words]])
    print(json.dumps(report, indent=2))
