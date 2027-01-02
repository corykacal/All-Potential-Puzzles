"""Exact checkpoint transfer for raw tilt commands. See research/tilt/attempt_transfer.md."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise
import unittest

if __package__:
    from .solution_size import program
    from .tilt_space import DIRECTIONS, commands, compile_maze, slide
else:
    from solution_size import program
    from tilt_space import DIRECTIONS, commands, compile_maze, slide


def cap(code, letters):
    return 32+2*code, 32+2*(2*letters-1-code), 32


@dataclass
class Circuit:
    width: F
    radius: F
    pads: tuple
    boxes: dict
    legs: dict

    def remaining(self, leg, progress, xy, reverse=False):
        """Minimum suffix bill on the specified chain from a legal pose.

        Progress is graph distance along this chain, in [0,32]. At a room
        vertex the reference must be on the collapsed level. The caller
        supplies the chain and progress, not just a vertical coordinate.
        """
        if not 0 <= progress <= 32:
            raise ValueError('Progress must lie on the chain')
        u, v, _ = leg
        keys = self.legs[leg]
        if reverse:
            v, keys = u, keys[::-1]
        bill = [0, 0, 32-progress]
        p = list(xy)
        for i, key in enumerate(keys):
            lo, hi = self.boxes[key][2]
            assert hi-lo+2*self.radius == 4
            if progress >= 4*(i+1)-2*self.radius:
                continue
            for axis, (left, right) in enumerate(self.boxes[key][:2]):
                y = min(right-self.radius, max(left+self.radius, p[axis]))
                bill[axis] += abs(y-p[axis])
                p[axis] = y
        for axis in (0, 1):
            bill[axis] += abs(p[axis]-self.pads[v][axis])
        return tuple(bill)

    def can_finish(self, leg, progress, xy, spent, letters):
        if spent[2] != progress:
            return False
        rest = self.remaining(leg, progress, xy)
        return all(x+y <= z for x, y, z in zip(spent, rest, cap(leg[2], letters)))


def circuit(table):
    """Two stations per state. Each row is a complete, nonempty alphabet."""
    n = len(table)
    if not n or not table[0]:
        raise ValueError('Expected states and commands')
    k = len(table[0])
    if any(len(row) != k or any(v not in range(n) for v in row) for row in table):
        raise ValueError('Invalid transition table')
    legs = [(2*q+p, 2*v+1-p, p*k+i) for q, row in enumerate(table)
            for p in range(2) for i, v in enumerate(row)]
    a = F(1, 100*(2*n+len(legs)+1))
    r = a/3
    c = [2+4*j*a for j in range(2*n)]
    cols = [(b-a, b) for b in c]
    pads = tuple((b-r, F(3), -r) for b in c)
    boxes, routes = {}, {}
    ceiling = F(5)
    h = 4-2*r
    for j, leg in enumerate(sorted(legs, key=lambda item: item[0]+item[1])):
        u, v, m = leg
        peak, valley = 4+4*j*a, 1+8*j*a
        last = 2+4*j*a
        second = 16+m-4*r+(c[u]+c[v])/2+valley-peak
        high = 16+(2*k-1-m)-4*r+valley+last-peak
        b = len(cols)
        cols.extend(((peak, peak+a), (valley-a, valley), (second, second+a)))
        ceiling = max(ceiling, high+2*a)
        bands = ((peak, peak+a), (valley-a, valley), (high, high+a), (last-a, last))
        shafts = []
        for i, (x, y) in enumerate(pairwise((u, b, b+1, b+2, v))):
            span = min(cols[x][0], cols[y][0]), max(cols[x][1], cols[y][1])
            boxes['row', j, i] = span, bands[i], (h, h+a)
            for endpoint in (x, y):
                key = 'shaft', j, i, endpoint
                boxes[key] = cols[endpoint], bands[i], (F(0), h)
                shafts.append(key)
        routes[leg] = tuple(shafts)
    for i, col in enumerate(cols):
        boxes['col', i] = col, (-a, ceiling), (-a, F(0))
    return Circuit(a, r, pads, boxes, routes)


def stops(maze):
    """Discover all stops reachable from any pad by sliding through raw voxels."""
    free = maze.voxels()
    names = list(maze.states)
    ids = {p: i for i, p in enumerate(names)}
    table = []
    for p in names:
        row = []
        for d in DIRECTIONS:
            q = slide(free, p, d)
            if q not in ids:
                ids[q] = len(names)
                names.append(q)
            row.append(ids[q])
        table.append(tuple(row))
    return tuple(table)


def decode_legs(board, letters):
    """Recover accepted commands from measured forward and reverse costs."""
    prices = {cap(m, letters): m for m in range(2*letters)}
    out = {}
    for leg in board.legs:
        u, v, _ = leg
        for reverse, start, end in ((False, u, v), (True, v, u)):
            bill = board.remaining(leg, 0, board.pads[start][:2], reverse)
            phase, action = divmod(prices[bill], letters)
            if start % 2 == phase:
                if (start, action) in out:
                    raise AssertionError('Ambiguous next checkpoint')
                out[start, action] = end
    return out


def deferred(table):
    """Tilt ports for idle, live, spoiled. Codes 0..3 mean wait, spoil, fire, cancel."""
    k = len(table[0])
    width = (max(4, k)-1).bit_length()
    ports = [(s, None, False) for s in range(2*len(table))]
    ports.extend((s, i, bad) for s in range(2*len(table))
                 for i in range(k) for bad in (False, True))
    indices = {state: j for j, state in enumerate(ports)}
    stride = (1 << width)-1

    def target(state, code):
        s, i, bad = state
        if i is None:
            return (s, code, False) if code < k else state
        if code == 3:
            return s, None, False
        if code == 1:
            return s, i, True
        if code == 2 and not bad:
            q, p = divmod(s, 2)
            return 2*table[q][i]+1-p, None, False
        return state

    binary = []
    for j, port in enumerate(ports):
        for node in range(1, stride+1):
            binary.append(tuple(j*stride+t-1 if t <= stride else
                                indices[target(port, t-stride-1)]*stride
                                for t in (2*node, 2*node+1)))
    return compile_maze(binary), {s: j*stride for s, j in indices.items()}, width


class Attempts(unittest.TestCase):
    def test_two_meters(self):
        for k in (1, 2, 3, 6):
            table = tuple(tuple((u+i+1) % (2*k+1) for i in range(k))
                          for u in range(2*k+1))
            board = circuit(table)

            def pair(bill):
                x, y, z = bill
                return x+(k+1)*z, y+(k+1)*z

            caps = [pair(cap(m, k)) for m in range(2*k)]
            self.assertLess(max(max(p) for p in caps), 64*(k+1))
            for leg in board.legs:
                bill = pair(board.remaining(leg, 0, board.pads[leg[0]][:2]))
                admitted = [j for j, limits in enumerate(caps)
                            if all(x <= y for x, y in zip(bill, limits))]
                self.assertEqual(admitted, [leg[2]])

    def test_small_geometry(self):
        for table in (((0, 0),), ((1,), (2,), (0,))):
            board = circuit(table)
            self.assertEqual(len(board.boxes), len(board.pads)+15*len(board.legs))
            for (i, p), (j, q) in combinations(board.boxes.items(), 2):
                overlaps = [min(b, d)-max(a, c) for (a, b), (c, d) in zip(p, q)]
                s, room = (i, j) if i[0] == 'shaft' else (j, i)
                if s[0] == 'shaft' and room in (('col', s[3]), ('row', s[1], s[2])):
                    self.assertEqual(overlaps, [board.width, board.width, 0])
                else:
                    self.assertLessEqual(min(overlaps), -board.width)
            observed = decode_legs(board, len(table[0]))
            self.assertEqual(observed, {(2*u+p, i): 2*v+1-p
                             for u, row in enumerate(table) for i, v in enumerate(row)
                             for p in range(2)})

    def test_live_or_spoiled(self):
        board = circuit(((0, 0),))
        leg = (0, 1, 0)
        start = board.pads[0][:2]
        r = board.radius
        self.assertTrue(board.can_finish(leg, 0, start, (0, 0, 0), 2))
        # A short y loop returns to the identical position with lost travel.
        self.assertFalse(board.can_finish(leg, 0, start, (0, 2*r, 0), 2))
        # Enter the first shaft of a canonical play. Check both collar limits.
        key = board.legs[leg][0]
        y = board.boxes[key][1][0]+r
        for s in (r, 2*r, 2, 4-2*r, 4-r, 4):
            self.assertTrue(board.can_finish(leg, s, (start[0], y), (0, y-3, s), 2))
            self.assertFalse(board.can_finish(leg, s, (start[0], y), (0, y-3, s+r), 2))
        # In either collar a sphere can use r/10 of extra room there,
        # since sqrt(3)/2 < 9/10. On exit it can start moving toward P.
        xy = start[0]+r/10, y
        self.assertTrue(board.can_finish(leg, 4-r/2, xy, (r/10, y-3, 4-r/2), 2))
        self.assertFalse(board.can_finish(leg, r/2, (start[0], y-r/10),
                                          (0, y-3+r/10, r/2), 2))

    def test_every_raw_tilt(self):
        table, _ = program(4, 9)
        raw = stops(compile_maze(table))
        observed = decode_legs(circuit(raw), 6)
        self.assertEqual(observed, {(2*u+p, i): 2*v+1-p for u, row in enumerate(raw)
                                    for i, v in enumerate(row) for p in range(2)})
        p = 0

        def play(cmds):
            nonlocal p
            for d in cmds:
                p = observed[p, DIRECTIONS.index(d)]
            return p//2

        self.assertEqual(play(('+y',)), 0)
        self.assertGreaterEqual(play(('-x',)), len(table))
        self.assertEqual(play(('+x',)), 0)
        self.assertEqual(play(('+z',)+commands(1)), table[0][1])
        self.assertEqual(play(commands(1)), 0)
        self.assertEqual(play(commands(0)*4), len(table)-1)
        self.assertEqual(play(commands(0)), 0)
        print(f'{len(raw)} reachable stops, {len(observed)} priced raw commands')

    def test_pending_bit_inside_a_tilt_maze(self):
        maze, ids, width = deferred(((0, 0),))
        free = maze.voxels()
        pos = maze.states[ids[0, None, False]]
        sequence = [(1, (0, 1, False)), (0, (0, 1, False)), (1, (0, 1, True)),
                    (2, (0, 1, True)), (3, (0, None, False)), (1, (0, 1, False)),
                    (2, (1, None, False))]
        for code, state in sequence:
            for j in reversed(range(width)):
                for d in commands((code >> j) & 1):
                    pos = slide(free, pos, d)
            self.assertEqual(pos, maze.states[ids[state]])


if __name__ == '__main__':
    unittest.main()
