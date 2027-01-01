"""Exact word prices in signed linear gates. Letters are numbered from zero."""
from collections import deque
from fractions import Fraction as Q
from itertools import product
from math import lcm


def exact(x):
    if isinstance(x, float):
        raise TypeError('Use exact fractions for gate data')
    return Q(x)


def signed_grid(bounds, windows):
    """Intersect a box [0,bounds] with each window and sample its half-grid."""
    limits = tuple(map(exact, bounds))
    if not limits or min(limits) < 0:
        raise ValueError('Expected nonnegative slider bounds')
    rows = [[(tuple(c), exact(b)) for c, b in window] for window in windows]
    if not rows:
        raise ValueError('No openings')
    for window in rows:
        for c, b in window:
            if (len(c) != len(limits) or not set(c) <= {-1, 0, 1}
                    or not 1 <= sum(map(abs, c)) <= 2):
                raise ValueError('Each row must have one or two signed terms')
    scale = 2*lcm(*(x.denominator for x in limits),
                  *(b.denominator for w in rows for c, b in w))
    samples = [[] for _ in rows]
    for q in product(*(range(int(scale*b)+1) for b in limits)):
        occupied = False
        for i, window in enumerate(rows):
            if all(sum(a*x for a, x in zip(c, q)) <= scale*b for c, b in window):
                if occupied:
                    raise ValueError('The closed openings intersect')
                samples[i].append(tuple(Q(x, scale) for x in q))
                occupied = True
    if not all(samples):
        raise ValueError('An opening is empty')
    return samples


class Machine:
    """Normalize the table of best arrival costs after every letter."""
    def __init__(self, windows, weights, rail):
        self.weights = tuple(map(exact, weights))
        self.rail = exact(rail)
        if not self.weights or min(self.weights) <= 0 or self.rail <= 0:
            raise ValueError('Use strictly positive travel prices')
        self.windows = [tuple(tuple(map(exact, p)) for p in w) for w in windows]
        if not self.windows or not all(self.windows):
            raise ValueError('Use a nonempty list of nonempty sample sets')
        if any(len(p) != len(self.weights) or min(p) < 0 for w in self.windows for p in w):
            raise ValueError('Check the coordinates of the samples')
        self.alphabet = range(len(self.windows))
        self.origin = (0,)*len(self.weights)
        self.windows.append((self.origin,))
        self.start = (-1, (Q(0),))
        self._rows = {}

    def dist(self, x, y):
        return sum(w*abs(a-b) for w, a, b in zip(self.weights, x, y))

    def step(self, state, letter):
        if letter not in self.alphabet:
            raise ValueError('Unknown letter')
        last, costs = state
        if (last, letter) not in self._rows:
            self._rows[last, letter] = tuple(
                tuple(self.dist(x, y) for x in self.windows[last]) for y in self.windows[letter])
        nxt = [min(u+v for u, v in zip(costs, row)) for row in self._rows[last, letter]]
        carry = min(nxt)
        return (letter, tuple(v-carry for v in nxt)), self.rail+carry

    def finish(self, state):
        last, costs = state
        return 2*self.rail+min(v+self.dist(p, self.origin)
                               for v, p in zip(costs, self.windows[last]))

    def price(self, word):
        state, total = self.start, 0
        for a in word:
            state, cost = self.step(state, a)
            total += cost
        return total+self.finish(state)


def trials(left, right):
    """Build a spanning tree of reachable product states and its sparse tests."""
    if tuple(left.alphabet) != tuple(right.alphabet) or not left.alphabet:
        raise ValueError('Use the same nonempty label set')
    initial = left.start, right.start, None, False
    queue = deque([initial])
    paths = {initial: ()}
    tests = []
    while queue:
        s = queue.popleft()
        p, q, last, odd = s
        path = paths[s]
        if odd:
            tests.append(path)
        for a in left.alphabet:
            if a == last:
                continue
            child = left.step(p, a)[0], right.step(q, a)[0], a, not odd
            extended = path+(a,)
            if child not in paths:
                paths[child] = extended
                queue.append(child)
            elif odd:
                # The child is even. Its previous letter is a.
                suffix = next(b for b in left.alphabet if b != a)
                tests.append(extended+(suffix,))
            else:
                tests.append(extended)
    return len(paths), tests


def distinguish(left, right):
    """Return a separating reduced word if any exists, otherwise None."""
    _, tests = trials(left, right)
    return next((w for w in tests if left.price(w) != right.price(w)), None)
