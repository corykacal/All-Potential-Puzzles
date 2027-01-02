"""Kinds of moves of two-position pieces, and networks of parts that look at each other.

See research/universal/kinds_of_moves.md.

kind(moves)            the class of a list of reversible moves in the classification of
                       Aaronson, Grier and Schaeffer (arXiv 1504.05155, Theorem 3)
census(n)              how many of the moves on n switches belong to each class
families(move, n)      which settings of n switches can be joined, when the move may be
                       used on any pieces in any order
Coins(puzzle)          any puzzle on coins, one coin turned per press
levers(moves, start)   any puzzle whose moves can be undone as one lever per passage
TwoNeighbours(puzzle)  any puzzle on coins that each look at two other coins, one press
                       for one press
fewest_coins(p, c)     a search for the go-anywhere puzzle with p positions on c coins

A setting of n switches is a number below 2^n, and a move is the list of its 2^n images.
A puzzle is (number of positions, list of buttons), and a button is a list whose entries
are the next position or None when the press is blocked.

Run `python -B lab/kinds_of_moves.py` for the tables of the note.
"""
from collections import Counter, deque
from functools import reduce
from itertools import permutations, product
from math import gcd


def ones(x):
    return bin(x).count('1')


def size_of(move):
    n = len(move).bit_length() - 1
    if len(move) != 1 << n or sorted(move) != list(range(1 << n)):
        raise ValueError('a move must be a permutation of all settings')
    return n


def affine(move):
    """Return (columns, constant) if the move is linear up to a constant, else None."""
    n, b = size_of(move), move[0]
    cols = [move[1 << i] ^ b for i in range(n)]
    image = [b]
    for i in range(n):
        image += [x ^ cols[i] for x in image]
    return (cols, b) if image == list(move) else None


NAMES = (
    'swaps only', 'swaps, NOTNOT', 'swaps, NOT',
    'T6', 'T6, NOTNOT', 'T6, NOT', 'T4', 'F4', 'T4, NOTNOT', 'T4, NOT',
    'CNOTNOT', 'CNOTNOT, NOT', 'CNOT',
    'Fredkin', 'C_k', 'Fredkin, NOTNOT', 'Fredkin, NOT', 'Toffoli',
)


def kind(moves):
    """The smallest class that contains all the moves. C_k is returned as 'C_3', 'C_4', ..."""
    moves = [list(m) for m in moves]
    shifts = [[ones(y) - ones(x) for x, y in enumerate(m)] for m in moves]
    k = reduce(gcd, (abs(s) for row in shifts for s in row), 0)
    linear = [affine(m) for m in moves]
    if None in linear:
        if k == 0:
            return 'Fredkin'
        if k >= 3:
            return f'C_{k}'
        if k == 2:
            return 'Fredkin, NOTNOT'
        if all(len({s % 2 for s in row}) == 1 for row in shifts):
            return 'Fredkin, NOT'
        return 'Toffoli'
    flips = [b for _, b in linear]
    end = '' if not any(flips) else (', NOT' if any(ones(b) % 2 for b in flips) else ', NOTNOT')
    if all(ones(c) == 1 for cols, _ in linear for c in cols):
        return {'': 'swaps only'}.get(end, 'swaps' + end)
    if all(ones(a & b) % 2 == (i == j) for cols, _ in linear
           for i, a in enumerate(cols) for j, b in enumerate(cols)):
        if all(ones(c) % 4 == 1 for cols, _ in linear for c in cols):
            return 'T6' + end
        if end and k % 4 == 0:
            return 'F4'
        return 'T4' + end
    if all(ones(c) % 2 for cols, _ in linear for c in cols):
        return 'CNOTNOT' + (', NOT' if end == ', NOT' else '')
    return 'CNOT'


def toggles(k, when):
    """Turn k switches over if `when` of the number of ones holds, else do nothing."""
    full = (1 << k) - 1
    return [x ^ full if when(ones(x)) else x for x in range(1 << k)]


def times(*moves):
    """Use moves on separate pieces at the same time."""
    image = [0]
    at = 0
    for m in moves:
        image = [x | y << at for y in m for x in image]
        at += size_of(m)
    return image


NOT = [1, 0]
NOTNOT = [3, 2, 1, 0]
CNOT = [0, 3, 2, 1]                                     # the first switch turns the second
CNOTNOT = [x ^ 6 if x & 1 else x for x in range(8)]
TOFFOLI = [x ^ 4 if x & 3 == 3 else x for x in range(8)]
FREDKIN = [x ^ 6 if x & 1 and (x >> 1 ^ x >> 2) & 1 else x for x in range(8)]


def C(k):
    return toggles(k, lambda w: w in (0, k))


def T(k):
    return toggles(k, lambda w: w % 2 == 1)


def F(k):
    return toggles(k, lambda w: w % 2 == 0)


def census(n):
    return Counter(kind([m]) for m in permutations(range(1 << n)))


def orthogonal(n, weights):
    """All lists of n columns of the given weights with pairwise even overlap."""
    pool = [c for c in range(1, 1 << n) if ones(c) in weights]

    def go(cols):
        if len(cols) == n:
            yield tuple(cols)
            return
        for c in pool:
            if all(ones(c & d) % 2 == 0 for d in cols):
                yield from go(cols + [c])
    return go([])


def families(move, n, swaps=False):
    """Groups of settings of n switches that can be joined, each as a sorted list."""
    k = size_of(move)
    places = list(permutations(range(n), k))
    near = [[] for _ in range(1 << n)]
    for p in places:
        for x in range(1 << n):
            small = sum((x >> q & 1) << i for i, q in enumerate(p))
            y = x
            for i, q in enumerate(p):
                y = y & ~(1 << q) | (move[small] >> i & 1) << q
            if y != x:
                near[x].append(y)
                near[y].append(x)
    if swaps:
        for x in range(1 << n):
            for i in range(n):
                for j in range(i):
                    if (x >> i ^ x >> j) & 1:
                        near[x].append(x ^ (1 << i | 1 << j))
    seen, groups = set(), []
    for x in range(1 << n):
        if x in seen:
            continue
        seen.add(x)
        group, todo = [], [x]
        while todo:
            y = todo.pop()
            group.append(y)
            for z in near[y]:
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        groups.append(sorted(group))
    return groups


def longest(move, n):
    """The largest number of presses needed between two joined settings of n switches."""
    k = size_of(move)
    sets = list(permutations(range(n), k))
    far = 0
    for s in range(1 << n):
        dist, todo = {s: 0}, deque([s])
        while todo:
            x = todo.popleft()
            for p in sets:
                small = sum((x >> q & 1) << i for i, q in enumerate(p))
                y = x
                for i, q in enumerate(p):
                    y = y & ~(1 << q) | (move[small] >> i & 1) << q
                if y not in dist:
                    dist[y] = dist[x] + 1
                    todo.append(y)
        far = max(far, max(dist.values()))
    return far


# Networks

class Coins:
    """Any puzzle on 2^d - 1 coins (one more if some press keeps the position)."""

    def __init__(self, puzzle):
        self.positions, self.buttons = puzzle
        d = 0
        while 1 << d < self.positions:
            d += 1
        self.first = 0 if any(b[p] == p for b in self.buttons for p in range(self.positions)) else 1
        self.coins = (1 << d) - self.first

    def read(self, state):
        """The number of the position is the exclusive or of the numbers of the coins that are up."""
        return reduce(lambda a, i: a ^ (i + self.first) if state >> i & 1 else a,
                      range(self.coins), 0)

    def press(self, b, state):
        p = self.read(state)
        q = self.buttons[b][p] if p < self.positions else None
        return None if q is None else state ^ 1 << (p ^ q) - self.first


def faithful(puzzle, machine, starts, check=None):
    """Press every button in every state that can be reached. Both sides must always agree."""
    positions, buttons = puzzle
    seen, todo = set(), []
    for p, s in starts:
        if machine.read(s) != p:
            return False
        if s not in seen:
            seen.add(s)
            todo.append(s)
    while todo:
        s = todo.pop()
        p = machine.read(s)
        for b, row in enumerate(buttons):
            t = machine.press(b, s)
            if (t is None) != (row[p] is None):
                return False
            if t is None:
                continue
            if machine.read(t) != row[p] or (check and not check(s, t)):
                return False
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return True


def levers(passages, start=0):
    """One lever per passage, which turns whenever the passage is used.

    Returns {setting: position} for every legal setting. Two legal settings that differ in
    one lever always show two positions joined by this passage."""
    legal = {0: start}
    todo = [0]
    while todo:
        s = todo.pop()
        for i, (a, b) in enumerate(passages):
            if legal[s] in (a, b):
                t, q = s ^ 1 << i, a + b - legal[s]
                if t not in legal:
                    legal[t] = q
                    todo.append(t)
                elif legal[t] != q:
                    raise AssertionError('a setting shows two positions')
    return legal


def lever_rule(passages, start, setting, positions):
    """The rule in one line: count the turned levers at every place. Returns the position, or None."""
    odd = [start == p for p in range(positions)]
    for i, (a, b) in enumerate(passages):
        if setting >> i & 1:
            odd[a] ^= True
            odd[b] ^= True
    places = [p for p in range(positions) if odd[p]]
    return places[0] if len(places) == 1 else None


class TwoNeighbours:
    """Any puzzle in which no press is blocked, on coins that all move at once.

    Every coin is set by a rule that reads at most two other coins and the button. The machine
    works ahead. For every list of buttons that may come next it is already computing the position
    that they lead to."""

    def __init__(self, puzzle):
        self.positions, self.buttons = puzzle
        k = 1
        while 1 << k < self.positions:
            k += 1
        self.k, self.depth = k, 2 * k
        letters = range(len(self.buttons))
        self.rule, self.names = {}, {}

        def name(*key):
            return self.names.setdefault(key, len(self.names))

        # ('x', age, i): bit i of the position `age` presses ago
        # ('v', level, w, y, j): bit j of the position after the presses w, if the bits of the
        #   source that are still open are y
        # ('a' and 'b', level, w, y, j): the two halves of a choice by one bit
        for i in range(k):
            name('x', 0, i)
            for age in range(1, self.depth - 1):
                self.rule[name('x', age, i)] = ('copy', lambda b, n=('x', age - 1, i): (n,))
        for lev in range(1, k + 1):
            for y in product((0, 1), repeat=k - lev):
                for j in range(k):
                    for w in product(letters, repeat=self.depth - 2 * lev + 1):
                        source = ('x', 2 * lev - 2, lev - 1)
                        for side in (0, 1):
                            key = name('ab'[side], lev, w, y, j)
                            if lev == 1:
                                self.rule[key] = ('table', lambda b, n=source, s=side, w=w, y=y, j=j: (
                                    (n,), s, self.after((b,) + w, (s,) + y) >> j & 1))
                            else:
                                self.rule[key] = ('half', lambda b, n=source, s=side, w=w, y=y, j=j, lev=lev: (
                                    (n, ('v', lev - 1, (b,) + w, (s,) + y, j)), s))
                    for w in product(letters, repeat=self.depth - 2 * lev):
                        key = name('x', 0, j) if lev == k else name('v', lev, w, y, j)
                        self.rule[key] = ('or', lambda b, w=w, y=y, j=j, lev=lev: (
                            ('a', lev, (b,) + w, y, j), ('b', lev, (b,) + w, y, j)))
        self.coins = len(self.names)
        self.most = 0

    def after(self, word, bits):
        p = sum(b << i for i, b in enumerate(bits))
        p = p if p < self.positions else 0
        for b in word:
            p = self.buttons[b][p]
        return p

    def begin(self, p):
        """A setting that shows p, with all work ahead filled in."""
        state = [0] * self.coins
        for key, at in self.names.items():
            if key[0] == 'x':
                state[at] = p >> key[2] & 1
            else:
                q = p
                for b in key[2]:
                    q = self.buttons[b][q]
                state[at] = q >> key[4] & 1
                if key[0] in 'ab' and (p >> key[1] - 1 & 1) != 'ab'.index(key[0]):
                    state[at] = 0
        return tuple(state)

    def read(self, state):
        return sum(state[self.names['x', 0, i]] << i for i in range(self.k))

    def press(self, b, state):
        new = [0] * self.coins
        for at, (what, needs) in self.rule.items():
            got = needs(b)
            if what == 'copy':
                new[at], look = state[self.names[got[0]]], 1
            elif what == 'or':
                new[at], look = state[self.names[got[0]]] | state[self.names[got[1]]], 2
            elif what == 'table':
                (n,), side, value = got
                new[at], look = value if state[self.names[n]] == side else 0, 1
            else:
                ns, side = got
                new[at] = state[self.names[ns[1]]] if state[self.names[ns[0]]] == side else 0
                look = 2
            self.most = max(self.most, look)
        return tuple(new)


def fewest_coins(p, c):
    """Give some settings of c coins one of p names such that every named setting has a neighbour
    with each other name. Returns the names (None for settings that are not used), or None."""
    size, all_names = 1 << c, (1 << p) - 1
    if p - 1 > c:
        return None
    # allowed[v] has bit d for name d and bit p for not used
    allowed = [all_names | 1 << p] * size
    allowed[0] = 1
    for i in range(p - 1):
        allowed[1 << i] = 1 << i + 1

    def solve(a):
        while True:
            best = None
            forced = False
            for v in range(size):
                if not a[v]:
                    return None
                if a[v] & a[v] - 1 or a[v] >> p:
                    continue
                for d in range(p):
                    if a[v] >> d & 1:
                        continue
                    near = [v ^ 1 << i for i in range(c)]
                    if any(a[u] == 1 << d for u in near):
                        continue
                    near = [u for u in near if a[u] >> d & 1]
                    if not near:
                        return None
                    if len(near) == 1:
                        a[near[0]] = 1 << d
                        forced = True
                        break
                    if best is None or len(near) < len(best[0]):
                        best = near, d
                if forced:
                    break
            if forced:
                continue
            if best is None:
                return a
            near, d = best
            for u in near:
                b = a[:]
                b[u] = 1 << d
                done = solve(b)
                if done:
                    return done
                a[u] &= ~(1 << d)
                if not a[u]:
                    return None
            return None

    done = solve(allowed)
    if done is None:
        return None
    return [next((d for d in range(p) if a == 1 << d), None) for a in done]


SIX_COINS = [int(c) for c in
             '2300313242314042341420140123231013400421132412032232410300413432']


def good_names(names, p):
    """Every named setting sees all other names after one turn."""
    c = len(names).bit_length() - 1
    return all(n is None or {names[v ^ 1 << i] for i in range(c)} >= set(range(p)) - {n}
               for v, n in enumerate(names))


SMALLEST = [
    ('swaps only', [0, 2, 1, 3]), ('swaps, NOTNOT', NOTNOT), ('swaps, NOT', NOT),
    ('T6', T(6)), ('T6, NOTNOT', [x ^ 3 for x in T(6)]), ('T6, NOT', [x ^ 1 for x in T(6)]),
    ('T4', T(4)), ('F4', F(4)), ('T4, NOTNOT', [x ^ 3 for x in T(4)]),
    ('T4, NOT', [x ^ 1 for x in T(4)]), ('CNOTNOT', CNOTNOT),
    ('CNOTNOT, NOT', [x ^ 1 for x in CNOTNOT]), ('CNOT', CNOT), ('Fredkin', FREDKIN),
    ('C_3', C(3)), ('C_4', C(4)), ('C_5', C(5)), ('Toffoli', TOFFOLI),
]


def main():
    for n in (1, 2, 3):
        print(n, 'switches', dict(sorted(census(n).items(), key=lambda x: -x[1])))
    for name, move in SMALLEST:
        k = size_of(move)
        rows = []
        for n in range(k, max(k, 6) + 2):
            groups = families(move, n)
            rows.append(f'{n}:{len(groups)}')
        print(name, 'on', k, 'pieces, class', kind([move]), 'families', ' '.join(rows))
    for p, c in ((3, 2), (3, 3), (4, 3), (5, 4)):
        print(p, 'positions', c, 'coins', 'yes' if fewest_coins(p, c) else 'no')
    print('5 positions 6 coins', good_names(SIX_COINS, 5))


if __name__ == '__main__':
    main()
