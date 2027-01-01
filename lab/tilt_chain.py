"""Blind staircase programs with a budget of silent omissions."""
from collections import deque
from itertools import permutations


def _check(tracks, k):
    if type(k) is not int or k < 0:
        raise ValueError("Expected a nonnegative integer deletion budget")
    if not tracks or any(not isinstance(s, str) or not s for s in tracks):
        raise ValueError("Expected at least one nonempty target word")


def shortest(tracks, k):
    """Breadth-first search. A state stores worst progress for every budget."""
    tracks = tuple(tracks)
    _check(tracks, k)
    start = tuple((0,)*(k+1) for _ in tracks)
    finish = tuple((len(w),)*(k+1) for w in tracks)
    previous = {start: None}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        if state == finish:
            result = []
            while previous[state] is not None:
                state, letter = previous[state]
                result.append(letter)
            return ''.join(reversed(result))
        available = sorted({w[i] for w, row in zip(tracks, state)
                            for i in row if i < len(w)})
        for letter in available:
            successor = tuple(
                tuple(i + int(i < len(w) and w[i] == letter
                              and (not t or row[t-1] > i))
                      for t, i in enumerate(row))
                for w, row in zip(tracks, state))
            if successor not in previous:
                previous[successor] = state, letter
                queue.append(successor)
    raise AssertionError("Repeating each symbol k+1 times always works")


def periodic(word, k):
    """Return (eventual intercept, script). Factorial in alphabet size only."""
    _check([word], k)
    letters = sorted(set(word))
    best = None
    for rest in permutations(letters[1:]):
        order = (letters[0],) + rest
        offsets = {a: j for j, a in enumerate(order)}
        m = len(order)
        first, last = {}, {}
        tick = -1
        for a in word:
            tick += 1 + (offsets[a]-tick-1) % m
            first.setdefault(a, tick)
            last[a] = tick
        length = sum((last[a]-first[a])//m+1 for a in order)
        if best is None or length < best[0]:
            best = length, order, first, last
    length, order, first, last = best
    script = []
    for tick in range(max(last.values()) + k*m + 1):
        a = order[tick % m]
        if first[a] <= tick <= last[a] + k*m:
            script.append(a)
    return length, ''.join(script)


def cage(r, k):
    """Exact program for Z, then r copies of XY, then Z."""
    _check(['Z'], k)
    if type(r) is not int or r < 1:
        raise ValueError("Expected at least one XY pair")
    if k <= r-1:
        return 'Z'*(k+1) + 'XY'*(r+k) + 'Z'*(k+1)
    return 'ZXY'*(r+k) + 'Z'


def chambers(words):
    """Place independent positive-axis chains in separate x ranges."""
    cells = set()
    x = 0
    for w in words:
        if not w or any(a not in 'XYZ' for a in w) or any(
                a == b for a, b in zip(w, w[1:])):
            raise ValueError("Use X Y Z with an axis change at every step")
        p = [x, 0, 0]
        cells.add(tuple(p))
        for a in w:
            p['XYZ'.index(a)] += 1
            cells.add(tuple(p))
        x = p[0]+2
    return cells


def source(words, plate=None):
    if __package__:
        from .tilt_solid import scad
    else:
        from tilt_solid import scad
    return scad(chambers(words), pitch=18, B=7, a=2, r=1.25, wall=2, plate=plate)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tracks', nargs='+')
    parser.add_argument('-k', type=int, default=1)
    parser.add_argument('--plate', type=int)
    parser.add_argument('--periodic', action='store_true')
    args = parser.parse_args()
    if args.plate is not None:
        print(source(args.tracks, args.plate))
    elif args.periodic:
        if len(args.tracks) != 1:
            parser.error('periodic requires one track')
        print(periodic(args.tracks[0], args.k))
    else:
        print(shortest(args.tracks, args.k))
