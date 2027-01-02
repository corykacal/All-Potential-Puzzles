"""Eleven-tilt binary automata. See research/tilt/tilt_space.md.

The constructor emits axial segments, which can be expanded into free voxels.
A tilt slides one point to the end of its free run. The checker derives all
reachable local moves from the voxels, including malformed directions.
"""
from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from math import isqrt

DIRECTIONS = ('+x', '-x', '+y', '-y', '+z', '-z')
TAIL = ('+y', '+x', '+z', '+x', '+y', '+z', '-y', '-x', '-z', '+x')


def commands(bit):
    if bit not in (0, 1):
        raise ValueError('Expected a bit')
    return (('+z', '-z')[bit],) + TAIL


def opposite(d):
    return ('+' if d[0] == '-' else '-') + d[1]


def shift(p, d, n=1):
    i = 'xyz'.index(d[1])
    return p[:i] + (p[i] + (n if d[0] == '+' else -n),) + p[i+1:]


def slide(free, p, d):
    while (q := shift(p, d)) in free:
        p = q
    return p


def decode(moves):
    """Return complete bits and whether the token is currently at a state."""
    result, bit, phase, latch = [], None, 0, None
    for d in moves:
        if d not in DIRECTIONS:
            raise ValueError('Invalid axis command')
        if latch:
            direction, end = latch
            if d != direction:
                continue
            phase, latch = end, None
        elif phase == 0:
            if d in ('+z', '-z'):
                bit, phase = int(d == '-z'), 1
            elif d == '-x':
                latch = ('+x', 0)
        else:
            seq = commands(bit)
            if d == seq[phase]:
                phase += 1
            elif d == opposite(seq[phase]):
                latch = (seq[phase], phase+1)
            elif d == opposite(seq[phase-1]):
                if phase == 1:
                    bit = 1-bit
                else:
                    latch = (seq[phase-1], phase)
        if phase == 11:
            result.append(bit)
            bit, phase = None, 0
    return tuple(result), phase == 0 and latch is None


def squares(groups):
    """Aligned powers-of-two squares via consecutive Morton index intervals."""
    sides = {q: 1 << (((len(g)-1).bit_length()+1) // 2) for q, g in groups.items()}
    cursor = 0
    for q in sorted(groups, key=lambda q: (-sides[q], q)):
        s = sides[q]
        x = y = i = 0
        t = cursor
        while t:
            x |= (t & 1) << i
            y |= ((t >> 1) & 1) << i
            t >>= 2
            i += 1
        yield q, x, y, s
        cursor += s*s


def route_heights(links, base, sign):
    """Assign a height per link. No input column or output row repeats there."""
    used_x, used_y = defaultdict(set), defaultdict(set)
    for key, (start, end) in links.items():
        a, b = used_x[start[0]], used_y[end[1]]
        color = 1
        while color in a or color in b:
            color += 1
        a.add(color)
        b.add(color)
        yield key, base + sign*4*color


@dataclass
class Maze:
    states: tuple
    routes: dict
    stops: dict
    segments: tuple

    def voxels(self):
        cells = set()
        for p, q in self.segments:
            i, = [j for j in range(3) if p[j] != q[j]]
            lo, hi = sorted((p[i], q[i]))
            cells.update(p[:i]+(t,)+p[i+1:] for t in range(lo, hi+1))
        return cells

    def check(self):
        """Check all six tilts from every turn and blind end by voxel replay."""
        free = self.voxels()
        expected = {}

        def require(p, changes):
            row = {d: changes.get(d, p) for d in DIRECTIONS}
            if p not in free or expected.setdefault(p, row) != row:
                raise AssertionError(('inconsistent turn', p))

        for q, p in enumerate(self.states):
            tail = shift(p, '-x', 5)
            require(p, {'+z': self.routes[q, 0][1], '-z': self.routes[q, 1][1],
                        '-x': tail})
            require(tail, {'+x': p})
        for (q, b), path in self.routes.items():
            seq = commands(b)
            stops = self.stops[q, b]
            for i in range(1, 11):
                before = self.routes[q, 1-b][1] if i == 1 else stops[i-1]
                require(path[i], {opposite(seq[i-1]): before, seq[i]: path[i+1],
                                  opposite(seq[i]): stops[i]})
                require(stops[i], {seq[i]: path[i+1]})
        for p, row in expected.items():
            for d, q in row.items():
                actual = slide(free, p, d)
                if actual != q:
                    raise AssertionError((p, d, 'wanted', q, 'got', actual))
        return len(expected)


def compile_maze(table):
    """Compile a nonempty sequence of pairs of zero-based destination indices."""
    n = len(table)
    if not n or any(len(row) != 2 or any(type(q) is not int or not 0 <= q < n
                                         for q in row) for row in table):
        raise ValueError('Two valid destination indices required per state')
    k = isqrt(n-1)+1
    states = tuple((8*(1+i % k), 8*(1+i // k), 0) for i in range(n))
    groups = defaultdict(list)
    for q, row in enumerate(table):
        for b, dest in enumerate(row):
            groups[dest].append((q, b))
    blocks = list(squares(groups))
    side = max(max(x, y)+s for _, x, y, s in blocks)
    deck = 4*(k+side+1)
    incoming = [{}, {}]
    outbound = {}
    merge = {}
    for dest, col, row, size in blocks:
        x, y = 8*(k+1+col), 8*(k+1+row)
        right = x+8*size-4
        high = y+8*size-4
        output = right, high, deck
        outbound[dest] = output, shift(states[dest], '-x', 4)
        for j, key in enumerate(groups[dest]):
            slot = x+8*(j % size), y+8*(j // size), deck
            incoming[key[1]][key] = states[key[0]], slot
            merge[key] = (right, slot[1], deck), (x-1, slot[1], deck), (right, y-1, deck)
    heights = dict(route_heights(outbound, deck, 1))
    routes, stops = {}, {}
    segments = {(shift(p, '-x', 5), p) for p in states}
    # Quiet comb at z=2 joins disconnected input components. No reachable stop
    # or blocking neighbor is added, and all stems already traverse this level.
    if k > 1:
        segments.add(((8, 8, 2), (8*k, 8, 2)))
        for j in range(1, k+1):
            segments.add(((8*j, 8, 2), (8*j, 8*k, 2)))
    for b, links in enumerate(incoming):
        for key, height in route_heights(links, 0, 1-2*b):
            source, slot = links[key]
            dest = table[key[0]][b]
            leader, landing = outbound[dest]
            h = heights[dest]
            row_end, row_back, col_back = merge[key]
            path = (source, (*source[:2], height), (source[0], slot[1], height),
                    (*slot[:2], height), slot, row_end, leader, (*leader[:2], h),
                    (leader[0], landing[1], h), (*landing[:2], h), landing, states[dest])
            rear = [source] + [shift(path[i], opposite(commands(b)[i]))
                               for i in range(1, 11)]
            rear[4], rear[5] = row_back, col_back
            routes[key], stops[key] = path, tuple(rear)
            segments.update(zip(rear, path[1:]))
    return Maze(states, routes, stops, tuple(sorted(segments)))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('rows', nargs='*', help='one pair per state, e.g. 1,0 2,0 0,2')
    parser.add_argument('--segments', action='store_true', help='list inclusive free segments')
    args = parser.parse_args()
    table = [tuple(map(int, row.split(','))) for row in args.rows] or [(1, 0), (2, 0), (0, 2)]
    maze = compile_maze(table)
    count = maze.check()
    print('State cells:', maze.states)
    print('Free cells:', len(maze.voxels()), 'Checked stops:', count)
    for bit in (0, 1):
        print(bit, *commands(bit))
    if args.segments:
        for p, q in maze.segments:
            print(*p, *q)
