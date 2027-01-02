"""Wheels left between two clicks while a toy is turned over. See research/universal/half_turn_flips.md.

A board has wheels, and bars that slide up and down. Every wheel has clicks, and at each click it leaves
some heights free for each bar. Between two clicks a height is free only if it is free at both.
A flip reverses gravity and every bar falls until the next height is not free. A turn moves one wheel
any distance one way. Bars settle at every stop on the way, or some may lag behind when lag is allowed.

Run: python half_turn_flips.py            the three kinds of gap, the small boards and Hourglass
"""
import collections, itertools, random

class Board:
    """free[i][t][j] is a bit mask of the heights that wheel i leaves free for bar j at click t. heights counts
    the heights 0..heights-1. ring[i] says whether the last click is followed by the first."""
    def __init__(self, heights, free, ring=None):
        self.heights, self.free = heights, free
        self.ring = ring or [True]*len(free)
        self.bars = len(free[0][0])

    def gaps(self, i):
        n = len(self.free[i])
        return [(t, (t+1) % n) for t in range(n if self.ring[i] and n > 1 else n-1)]

    def half(self):
        """The same board with a stop in the middle of every gap. Click t becomes stop 2t."""
        out = []
        for i, clicks in enumerate(self.free):
            row = []
            for t, c in enumerate(clicks):
                row.append(c)
                if any(t == a for a, _ in self.gaps(i)):
                    row.append(tuple(x & y for x, y in zip(c, clicks[(t+1) % len(clicks)])))
            out.append(row)
        return Board(self.heights, out, self.ring)

    def room(self, pos, j):
        m = (1 << self.heights)-1
        for i, t in enumerate(pos): m &= self.free[i][t][j]
        return m

    def fall(self, pos, hs, g):
        out = []
        for j, h in enumerate(hs):
            m = self.room(pos, j)
            while 0 <= h+g < self.heights and m >> (h+g) & 1: h += g
            out.append(h)
        return tuple(out)

    def fits(self, pos, hs):
        return all(self.room(pos, j) >> h & 1 for j, h in enumerate(hs))

    def turns(self, s, lag=False):
        pos, hs, g = s
        for i in range(len(pos)):
            n = len(self.free[i])
            for d in (1, -1):
                now, seen = {(pos[i], hs)}, set()
                while now:
                    later = set()
                    for t, h in now:
                        t2 = t+d
                        if self.ring[i]: t2 %= n
                        elif not 0 <= t2 < n: continue
                        if any(not self.free[i][t2][j] >> h[j] & 1 for j in range(self.bars)): continue
                        p2 = pos[:i]+(t2,)+pos[i+1:]
                        end = self.fall(p2, h, g)
                        yield p2, end, g
                        # a lagging bar may be anywhere on its way down
                        mid = itertools.product(*[range(a, b+g, g) for a, b in zip(h, end)]) if lag else (end,)
                        later |= {(t2, tuple(m)) for m in mid}
                    now = later-seen; seen |= now

    def moves(self, s, lag=False):
        pos, hs, g = s
        yield pos, self.fall(pos, hs, -g), -g
        yield from self.turns(s, lag)

    def distances(self, start, lag=False, goal=None):
        dist, todo = {start: 0}, [start]
        for s in todo:
            if goal and goal(s): return dist[s]
            for t in set(self.moves(s, lag)):
                if t not in dist: dist[t] = dist[s]+1; todo.append(t)
        return None if goal else dist

def stretches(mask, heights):
    """Maximal runs of free heights, as pairs (lowest, highest)."""
    out, h = [], 0
    while h < heights:
        if mask >> h & 1:
            a = h
            while h+1 < heights and mask >> (h+1) & 1: h += 1
            out.append((a, h))
        h += 1
    return out

def ends(left, right, heights):
    """For each common stretch of one bar, which click alone stops it below and above: L, R or - for both or the end stop."""
    out = []
    for a, b in stretches(left & right, heights):
        def holder(h):
            if not 0 <= h < heights: return '-'
            l, r = not left >> h & 1, not right >> h & 1
            return '-' if l and r else 'L' if l else 'R'
        out.append((a, b, holder(a-1), holder(b+1)))
    return out

def kind(left, right, heights):
    """Grade a gap. 'same': every rest and every flip is that of one of the two clicks. 'turn': each rest is, but a flip
    can change the click. 'two': two bars can be held by opposite clicks, so some rest belongs to neither."""
    bars = [ends(l, r, heights) for l, r in zip(left, right)]
    if not all(bars): return 'same'                     # some bar never lets the wheel into this gap
    for down in (2, 3):
        for a, b in itertools.permutations(range(len(bars)), 2):
            if any(e[down] == 'L' for e in bars[a]) and any(e[down] == 'R' for e in bars[b]): return 'two'
    for rows in itertools.product(*bars):
        marks = {e[k] for e in rows for k in (2, 3)}
        if {'L', 'R'} <= marks: return 'turn'
    return 'same'

def grade(board):
    return [[kind(board.free[i][a], board.free[i][b], board.heights) for a, b in board.gaps(i)] for i in range(len(board.free))]

def mask(hs): return sum(1 << h for h in set(hs))

def witness(heights, clicks, gap, size, lag=False):
    """A board around the given wheel in which a stop in the given gap helps, or None for a gap of kind 'same'.
    Returns board, start, goal (a place of the last wheel) and the fewest moves with and without stops in the gap.
    Kind 'two': one bar and one wheel are added, 3 moves against 2*size-1. The same with lag.
    Kind 'turn': one bar and one wheel, 2*size against 3*size-2. With lag two bars and two wheels, 4*size against 5*size-2."""
    left, right = clicks[gap[0]], clicks[gap[1]]
    what, n, e = kind(left, right, heights), len(left), [ends(l, r, heights) for l, r in zip(left, right)]
    if what == 'same': return None
    hs = [p[0][0] for p in e]                           # the other bars are kept at one height that fits
    window = [1 << h for h in hs]
    tall = max(heights, 3)
    # the first new bar moves freely at the two clicks of the gap and keeps the wheel from leaving them
    given = [c+(7 if t in gap else 0,) for t, c in enumerate(clicks)]
    if what == 'two':
        a, b, x, y, g = next((a, b, p[k], q[k], g) for k, g in ((0, -1), (1, 1)) for a, b in itertools.permutations(range(n), 2)
                             for p in e[a] for q in e[b] if p[k+2] == 'L' and q[k+2] == 'R')
        window[a], window[b] = mask((x, x+g)), mask((y, y+g))
        shut = list(window); shut[a], shut[b] = mask((x,)), mask((y,))
        new, old = (1, 0) if g == 1 else (0, 1)         # where the new bar rests along g, and the other way
        row = [tuple(window)+(3,), tuple(shut)+(1 << new,), tuple(window)+(3,)]
        for k in range(size): row += [tuple(window)+(1 << (old if (size-k) % 2 else new),), tuple(window)+(3,)]
        row.pop()                                       # the ring closes onto click 0
        hs[a], hs[b] = x, y
        return Board(tall, [given, row]), ((gap[0], 0), tuple(hs)+(old,), -g), 2, 3, 2*size-1
    a, b, p, q = next((a, b, p, q) for a in range(n) for b in range(n) for p in e[a] for q in e[b]
                      if {p[2], q[3]} == {'L', 'R'} and (a != b or p == q))
    x, y, first = p[0], q[1], gap[0] if p[2] == 'L' else gap[1]
    shut = list(window)
    if a == b: window[a], shut[a] = mask(range(x-1, y+2)), mask(range(x, y+1))
    else: window[a], shut[a], window[b], shut[b] = mask((x-1, x)), mask((x,)), mask((y, y+1)), mask((y,))
    hs[a] = x
    if b != a: hs[b] = y
    free = tuple(window)
    if not lag:
        row = [free+(3,)]
        for k in range(size): row += [tuple(shut)+(1 << k % 2,), free+(3,)]
        return (Board(tall, [given, row], [True, False]), ((first, 0), tuple(hs)+(0,), -1), 2*size, 2*size, 3*size-2)
    given = [c+(7,) for c in given]
    test = [free+(7, 7), tuple(shut)+(5, 7)]            # the test wheel catches the first new bar at an end
    row = [free+(7, 7)]
    for k in range(size): row += [free+((1, 4) if k % 2 == 0 else (4, 1)), free+(7, 7)]
    return (Board(tall, [given, test, row], [True, False, False]), ((first, 0, 0), tuple(hs)+(0, 0), -1), 2*size, 4*size, 5*size-2)
