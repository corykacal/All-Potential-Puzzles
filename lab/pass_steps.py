"""Run four fixed-substitution puzzles with the same four marked counters."""
from itertools import product

if __package__:
    from . import fixed_v as v
else:
    import fixed_v as v

HOME = '0123'
A, B, MARK = '1023', '2013', '3210'
THREE = ('1203', '3021', '0312')
FOUR = ('0132', '1230', '3120', '3012')


def inverse(p):
    return ''.join(str(p.index(i)) for i in HOME)


def route(level, word):
    """One move sends the counter at slot i to the digit at position i."""
    if type(level) is not int or level not in (1, 2, 3, 4):
        raise ValueError("Choose a level from 1 to 4")
    if not isinstance(word, str) or set(word)-set("ab"):
        raise ValueError("Use letters a and b")
    if level == 2:
        t = tuple(A if x == 'a' else B for x in word)
        return tuple(inverse(p) for p in reversed(t)) + (MARK,) + t + (MARK,)
    scans = {1: (A,), 3: THREE, 4: FOUR}
    return tuple(p for p in scans[level] for _ in word)


def replay(moves):
    """Track the destination of each counter rather than its incoming label."""
    state = HOME
    for p in moves:
        if ''.join(sorted(p)) != HOME:
            raise ValueError('Expected a permutation of four slots')
        state = ''.join(p[int(i)] for i in state)
    return state


def loop(moves):
    """Same instructions on the fixed housing using just the top swaps."""
    return tuple(x for p in moves
                 for x in v.top_words()[tuple(v.TOP[int(i)] for i in p)])


def discover():
    """Find a four-pass witness using only permutations of order dividing four."""
    from itertools import permutations
    pool = [''.join(p) for p in permutations(HOME)]
    pool = [p for p in pool if p != HOME and replay([p]*4) == HOME]
    for x, y, z in product(pool, repeat=3):
        t = inverse(replay((x, y, z)))
        if t not in pool:
            continue
        p = (x, y, z, t)
        if replay(c for c in p for _ in range(2)) != HOME:
            continue
        reject = replay(c for c in p for _ in range(3))
        if reject != HOME and replay([reject]*2) == HOME:
            return p
    raise AssertionError('No witness')


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', default='ba')
    args = parser.parse_args()
    for level in range(1, 5):
        moves = route(level, args.word)
        print(level, replay(moves), ' '.join(moves))
    print("First four-pass witness", *discover())
