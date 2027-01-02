"""A sealed block of equal loose balls, played only by tilting.

This program builds the block for a small puzzle, and then tries every order of
tilts from the start, to see whether the block shows exactly the puzzle.

THE MODEL
  Lattice units. Every ball has diameter 5. Every ball has its own private
  track, a union of straight tubes along the three axes. A tilt in one of the
  six directions lets all balls run at the same time, each on its own track,
  until each one is stopped by the end of its tube or by another ball. Two
  balls may not have centres closer than 5. All contacts used are exact,
  because 3*3 + 4*4 = 5*5.

THE BLOCK
  One ball is the walker. Its place in its maze is the place in a program.
  Every other ball is a bit. A bit ball has an H-shaped track: an upper
  corridor (value 0), a lower corridor (value 1), and one shaft between them.
  The walker works on a bit ball only by standing in its way.

THE INPUT
  A circuit of NAND gates that reads n position bits x and k free choice bits y
  and gives n next position bits and one bit "allowed". The puzzle has the move
  x -> next(x, y) whenever allowed(x, y) = 1.

Run:  python3 -B tilt_memory.py            (the standard small puzzles)
      python3 -B tilt_memory.py --long     (larger ones, some minutes)
"""
import itertools
import math
import random
import sys
from collections import deque

D2 = 25                                   # squared ball diameter
DIRS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
NAMES = ['+x', '-x', '+y', '-y', '+z', '-z']
AXIS = [0, 0, 1, 1, 2, 2]
SIGN = [1, -1, 1, -1, 1, -1]

# Measures of one cell (see the note for a drawing in words).
H = 12      # height of the upper corridor above the lower one
J = 12      # place of the shaft along x
R = 30      # right end of both corridors
W = 6       # how far the walker falls or rises in a WRITE
PITCH = 60  # distance from one cell to the next along y
STEP = 8    # distance between two neighbouring entrances of one corridor


# ---------------------------------------------------------------- tracks

class Track:
    """A union of axis-parallel tubes, kept as maximal straight runs."""

    def __init__(self):
        self.seg = [[], [], []]           # per axis: (fixed pair, lo, hi)

    def add(self, p, q):
        diff = [a for a in range(3) if p[a] != q[a]]
        assert len(diff) == 1, (p, q)
        a = diff[0]
        fixed = tuple(p[b] for b in range(3) if b != a)
        self.seg[a].append((fixed, min(p[a], q[a]), max(p[a], q[a])))

    def finish(self):
        self.runs = [{}, {}, {}]
        for a in range(3):
            by = {}
            for fixed, lo, hi in self.seg[a]:
                by.setdefault(fixed, []).append((lo, hi))
            for fixed, ivs in by.items():
                ivs.sort()
                out = [list(ivs[0])]
                for lo, hi in ivs[1:]:
                    if lo <= out[-1][1]:
                        out[-1][1] = max(out[-1][1], hi)
                    else:
                        out.append([lo, hi])
                self.runs[a][fixed] = [tuple(iv) for iv in out]

    def free(self, p, d):
        """How far the ball can run from p in direction d with nobody there."""
        a = AXIS[d]
        fixed = tuple(p[b] for b in range(3) if b != a)
        for lo, hi in self.runs[a].get(fixed, ()):
            if lo <= p[a] <= hi:
                return hi - p[a] if SIGN[d] > 0 else p[a] - lo
        return 0

    def segments(self):
        out = []
        for a in range(3):
            for fixed, ivs in self.runs[a].items():
                for lo, hi in ivs:
                    p, q = list(fixed), list(fixed)
                    p.insert(a, lo)
                    q.insert(a, hi)
                    out.append((tuple(p), tuple(q)))
        return out


def box_gap2(s, t):
    """Squared distance of two axis-parallel segments (as boxes)."""
    g = 0
    for a in range(3):
        lo1, hi1 = sorted((s[0][a], s[1][a]))
        lo2, hi2 = sorted((t[0][a], t[1][a]))
        g += max(0, lo2 - hi1, lo1 - hi2) ** 2
    return g


# ---------------------------------------------------------------- tilting

def reach_along(perp2):
    """Least distance along the tilt that two balls must keep, or 0."""
    if perp2 >= D2:
        return 0
    c = math.isqrt(D2 - perp2)
    if c * c < D2 - perp2:
        raise ValueError('a contact that is not exact was met')
    return c


def tilt(tracks, near, pos, d, movers=None):
    """One full tilt. near[i] lists the balls that can ever touch ball i.

    The travels k_i are the greatest solution of
      k_i <= free_i   and   k_i <= k_j + gap   for a ball j ahead of i.
    The result does not depend on the speeds of the balls (see the note).
    If movers is given, only these balls are free to run.
    """
    a, s = AXIS[d], SIGN[d]
    n = len(pos)
    k = [tracks[i].free(pos[i], d) if movers is None or i in movers else 0
         for i in range(n)]
    changed = True
    while changed:
        changed = False
        for i in range(n):
            if k[i] == 0:
                continue
            for j in near[i]:
                ahead = s * (pos[j][a] - pos[i][a])
                perp2 = sum((pos[j][b] - pos[i][b]) ** 2
                            for b in range(3) if b != a)
                if perp2 >= D2 or ahead <= 0:
                    continue
                if ahead - k[i] + k[j] >= 5:
                    continue
                lim = k[j] + ahead - reach_along(perp2)
                assert lim >= 0
                if lim < k[i]:
                    k[i] = lim
                    changed = True
    out = []
    for i in range(n):
        p = list(pos[i])
        p[a] += s * k[i]
        out.append(tuple(p))
    return tuple(out)


def tilt_by_steps(tracks, near, pos, d):
    """The same tilt, done one unit at a time with the greatest set of balls
    that can move together. Slow; used only to check tilt()."""
    a, s = AXIS[d], SIGN[d]
    pos = list(pos)
    n = len(pos)
    while True:
        move = {i for i in range(n) if tracks[i].free(pos[i], d) > 0}
        again = True
        while again:
            again = False
            for i in list(move):
                q = list(pos[i])
                q[a] += s
                for j in near[i]:
                    if j not in move and sum(
                            (q[b] - pos[j][b]) ** 2 for b in range(3)) < D2:
                        move.discard(i)
                        again = True
                        break
        if not move:
            return tuple(pos)
        for i in move:
            q = list(pos[i])
            q[a] += s
            pos[i] = tuple(q)


# ---------------------------------------------------------------- circuits

class Circuit:
    """NAND circuit. A source is ('x', i), ('y', j) or ('g', index)."""

    def __init__(self, n, k):
        self.n, self.k = n, k
        self.gates, self.seen = [], {}
        self.next, self.allowed = None, None

    def nand(self, a, b):
        key = tuple(sorted((a, b)))
        if key not in self.seen:
            self.gates.append(key)
            self.seen[key] = ('g', len(self.gates) - 1)
        return self.seen[key]

    def inv(self, a):
        return self.nand(a, a)

    def conj(self, a, b):
        return self.inv(self.nand(a, b))

    def true(self):
        a = ('x', 0)
        return self.nand(a, self.inv(a))

    def table(self, f, inputs):
        """A source for the truth table f (a dict from bit tuples to 0/1)."""
        vals = set(f.values())
        if vals == {1}:
            return self.true()
        if vals == {0}:
            return self.inv(self.true())
        m = len(inputs)
        for i in range(m):                # drop inputs that do not matter
            if all(f[b] == f[b[:i] + (1 - b[i],) + b[i + 1:]] for b in f):
                g = {b[:i] + b[i + 1:]: v for b, v in f.items()}
                return self.table(g, inputs[:i] + inputs[i + 1:])
        if m == 1:
            return inputs[0] if f[(1,)] else self.inv(inputs[0])
        f0 = {b[1:]: v for b, v in f.items() if b[0] == 0}
        f1 = {b[1:]: v for b, v in f.items() if b[0] == 1}
        s, rest = inputs[0], inputs[1:]
        if set(f0.values()) == {0}:
            return self.conj(s, self.table(f1, rest))
        if set(f1.values()) == {0}:
            return self.conj(self.inv(s), self.table(f0, rest))
        if set(f0.values()) == {1}:       # not s or f1
            return self.nand(s, self.inv(self.table(f1, rest)))
        if set(f1.values()) == {1}:       # s or f0
            return self.nand(self.inv(s), self.inv(self.table(f0, rest)))
        return self.nand(self.nand(s, self.table(f1, rest)),
                         self.nand(self.inv(s), self.table(f0, rest)))

    def run(self, x, y):
        val = {('x', i): x[i] for i in range(self.n)}
        val.update({('y', j): y[j] for j in range(self.k)})
        for g, (a, b) in enumerate(self.gates):
            val[('g', g)] = 1 - (val[a] & val[b])
        return tuple(val[s] for s in self.next), val[self.allowed]

    def moves(self):
        out = set()
        for x in itertools.product((0, 1), repeat=self.n):
            for y in itertools.product((0, 1), repeat=self.k):
                q, ok = self.run(x, y)
                if ok and q != x:
                    out.add((x, q))
        return out


def circuit_of_graph(n, edges):
    """A circuit for a list of one-way moves between numbers below 2**n."""
    def bits(v):
        return tuple((v >> i) & 1 for i in range(n))
    out = {}
    for u, v in edges:
        out.setdefault(u, []).append(v)
    width = max([len(v) for v in out.values()] + [1])
    k = max(1, math.ceil(math.log2(width))) if width > 1 else 0
    c = Circuit(n, k)
    inputs = [('y', j) for j in range(k)] + [('x', i) for i in range(n)]
    nxt, ok = [{} for _ in range(n)], {}
    for u in range(2 ** n):
        for w in range(2 ** k):
            b = tuple((w >> j) & 1 for j in range(k)) + bits(u)
            goals = out.get(u, [])
            v = goals[w] if w < len(goals) else u
            ok[b] = int(w < len(goals))
            for i in range(n):
                nxt[i][b] = (v >> i) & 1
    c.next = [c.table(nxt[i], inputs) for i in range(n)]
    c.allowed = c.table(ok, inputs)
    return c


# ---------------------------------------------------------------- program

class Program:
    """Instructions, one place in the block for each:
       SET1 b, SET0 b : one exit
       TEST b         : exit 0 if the bit is 0, exit 1 if it is 1
       CHOOSE         : the player picks exit 0 or exit 1
    Every ball has one SET1, one SET0 and one TEST at most."""

    def __init__(self, c):
        self.c = c
        self.ins = []                     # [kind, ball, half, exits]
        self.balls = []
        self.build()

    def ball(self, name):
        self.balls.append(name)
        return len(self.balls) - 1

    def emit(self, kind, ball, half, exits):
        self.ins.append([kind, ball, half, exits])
        return len(self.ins) - 1

    def build(self):
        c = self.c
        # next bits must come from gates, so that a write knows its value
        for i, s in enumerate(c.next):
            if s[0] != 'g':
                c.next[i] = c.inv(c.inv(s))
        if c.allowed[0] != 'g':
            c.allowed = c.inv(c.inv(c.allowed))
        live = set()
        todo = [s for s in c.next + [c.allowed]]
        while todo:
            s = todo.pop()
            if s in live:
                continue
            live.add(s)
            if s[0] == 'g':
                todo += list(c.gates[s[1]])
        self.size = sum(1 for s in live if s[0] == 'g')
        uses = [{}, {}]                   # per half: source -> balls
        reads = [{}, {}]                  # per half: (gate, slot) -> ball
        for h in (0, 1):
            for g, (a, b) in enumerate(c.gates):
                if ('g', g) not in live:
                    continue
                for slot, s in enumerate((a, b) if a != b else (a,)):
                    q = self.ball((h, s, g, slot))
                    uses[h].setdefault(s, []).append(q)
                    reads[h][g, slot] = q
            q = self.ball((h, c.allowed, 'allowed'))
            uses[h].setdefault(c.allowed, []).append(q)
            reads[h]['allowed'] = q
            for i in range(c.n):
                if ('x', i) not in uses[h]:
                    uses[h]['x', i] = [self.ball((h, ('x', i), 'shown only'))]
        self.register = [[uses[h]['x', i] for i in range(c.n)] for h in (0, 1)]
        for h in (0, 1):                  # gates also write the other register
            for i, s in enumerate(c.next):
                uses[h].setdefault(s, [])
                uses[h][s] = uses[h][s] + self.register[1 - h][i]
        label = {}
        fix = []                          # (instruction, exit index, label)

        def chain(kind, h, targets, goal):
            """Writes to all targets; returns the first place or the goal."""
            first = None
            last = None
            for q in targets:
                e = self.emit(kind, q, h, [None])
                if last is None:
                    first = e
                else:
                    self.ins[last][3][0] = e
                last = e
            if last is None:
                return goal
            fix.append((last, 0, goal))
            return first

        def join(e, slot, t):
            if isinstance(t, int):
                self.ins[e][3][slot] = t
            else:
                fix.append((e, slot, t))

        for h in (0, 1):
            order = [('y', j) for j in range(c.k) if ('y', j) in live]
            order += [('g', g) for g in range(len(c.gates)) if ('g', g) in live]
            names = [(h, s) for s in order] + [(h, 'end')]
            label[h, 'start'] = None
            for s, here, then in zip(order, names, names[1:]):
                targets = uses[h].get(s, [])
                if s[0] == 'y':
                    e = self.emit('CHOOSE', None, h, [None, None])
                    label[here] = e
                    join(e, 0, chain('SET0', h, targets, then))
                    join(e, 1, chain('SET1', h, targets, then))
                else:
                    a, b = c.gates[s[1]]
                    e = self.emit('TEST', reads[h][s[1], 0], h, [None, None])
                    label[here] = e
                    one = chain('SET1', h, targets, then)
                    zero = chain('SET0', h, targets, then)
                    join(e, 0, one)
                    if a != b:
                        e2 = self.emit('TEST', reads[h][s[1], 1], h,
                                       [None, None])
                        self.ins[e][3][1] = e2
                        join(e2, 0, one)
                        join(e2, 1, zero)
                    else:
                        join(e, 1, zero)
            e = self.emit('TEST', reads[h]['allowed'], h, [None, None])
            label[h, 'end'] = e
            e2 = self.emit('CHOOSE', None, h, [None, None])
            self.ins[e][3][1] = e2
            fix += [(e, 0, (h, 'start')), (e2, 0, (h, 'start')),
                    (e2, 1, (1 - h, 'start'))]
            label[h, 'start'] = label[names[0]]
        for e, slot, t in fix:
            self.ins[e][3][slot] = label[t]
        self.start = [label[h, 'start'] for h in (0, 1)]


# ---------------------------------------------------------------- the block

class Block:
    """Real coordinates for a program. Ball 0 is the walker."""

    def __init__(self, prog):
        self.prog = prog
        ins = prog.ins
        nb = len(prog.balls)
        into = [[] for _ in ins]          # wires that end at each place
        wires = []
        for e, (_, _, _, exits) in enumerate(ins):
            for slot, t in enumerate(exits):
                into[t].append(len(wires))
                wires.append((e, slot, t))
        fan = max(len(w) for w in into)
        span = STEP * (fan + 1)
        right = max(R, 3 + span) + 10     # x of the exits of the WRITEs
        lane = min(0, R - span) - 10      # x of the long runs along y
        level = [-20 - STEP * w for w in range(len(wires))]
        walker = Track()
        tracks = [walker]
        for b in range(nb):
            t = Track()
            y = PITCH * b
            t.add((0, y, H), (R, y, H))
            t.add((0, y, 0), (R, y, 0))
            t.add((J, y, 0), (J, y, H))
            tracks.append(t)
        self.zone = {}                    # rest places that belong elsewhere
        entry = [None] * len(ins)         # (x of hall end, direction, y, z)
        leave = {}                        # (instruction, slot) -> (x, y, z)
        free_cell = nb
        self.corner = {}
        for e, (kind, b, half, exits) in enumerate(ins):
            if kind == 'CHOOSE':
                y = PITCH * free_cell
                free_cell += 1
                entry[e] = (3, 1, y, 0)
                walker.add((3, y, 0), (3 + span, y, 0))
                walker.add((3, y, 0), (3, y - 8, 0))
                walker.add((3 + span, y, 0), (3 + span, y + 8, 0))
                leave[e, 0] = (3, y - 8, 0)
                leave[e, 1] = (3 + span, y + 8, 0)
                continue
            y = PITCH * b
            if kind in ('SET1', 'SET0'):
                m = -1 if kind == 'SET1' else 1      # side of the ball
                z = H if kind == 'SET1' else 0
                z2 = H - W if kind == 'SET1' else W
                entry[e] = (3, 1, y + 16 * m, z)
                walker.add((3, y + 16 * m, z), (3 + span, y + 16 * m, z))
                walker.add((3, y + 16 * m, z), (3, y + 4 * m, z))
                walker.add((3, y + 4 * m, z), (J + 3, y + 4 * m, z))
                walker.add((J + 3, y + 4 * m, z), (J + 3, y + 4 * m, z2))
                walker.add((J + 3, y + 4 * m, z2), (right, y + 4 * m, z2))
                walker.add((right, y + 4 * m, z2), (right, y + 22 * m, z2))
                leave[e, 0] = (right, y + 22 * m, z2)
            else:
                entry[e] = (R, -1, y - 10, -4)
                walker.add((R, y - 10, -4), (R - span, y - 10, -4))
                walker.add((R, y - 10, -4), (R, y + 10, -4))
                walker.add((R, y - 3, -4), (R - 10, y - 3, -4))
                walker.add((R, y + 10, -4), (R - 10, y + 10, -4))
                leave[e, 1] = (R - 10, y - 3, -4)
                leave[e, 0] = (R - 10, y + 10, -4)
        for t, ws in enumerate(into):
            x0, s, yf, zf = entry[t]
            # the deepest wire must come up farthest from the lane
            places = sorted(x0 + s * STEP * (i + 1) for i in range(len(ws)))
            for xf, w in zip(places, sorted(ws, key=lambda w: -level[w])):
                e, slot, _ = wires[w]
                xe, ye, ze = leave[e, slot]
                zw = level[w]
                pts = [(xe, ye, ze), (xe, ye, zw), (lane, ye, zw),
                       (lane, yf, zw), (xf, yf, zw), (xf, yf, zf)]
                for p, q in zip(pts, pts[1:]):
                    walker.add(p, q)
                self.zone[xf, yf, zf] = e          # still the old place
                for p in pts[1:5]:
                    self.zone[p] = e
                self.zone[pts[0]] = e
        for e, (kind, b, half, exits) in enumerate(ins):
            x0, s, y, z = entry[e]
            own = [(x0, y, z), (x0 + s * span, y, z)]
            if kind in ('SET1', 'SET0'):
                m = -1 if kind == 'SET1' else 1
                yb = PITCH * b
                z2 = H - W if kind == 'SET1' else W
                own += [(3, yb + 4 * m, z), (J + 3, yb + 4 * m, z),
                        (J + 3, yb + 4 * m, z2), (right, yb + 4 * m, z2)]
            elif kind == 'TEST':
                yb = PITCH * b
                own += [(R, yb - 3, -4), (R, yb + 10, -4)]
            for p in own:
                assert p not in self.zone
                self.zone[p] = e
        for t in tracks:
            t.finish()
        self.tracks = tracks
        self.entry = entry
        self.wires = wires
        self.near = self.find_near()
        self.extent = [
            (min(p[a] for t in tracks for s in t.segments() for p in s),
             max(p[a] for t in tracks for s in t.segments() for p in s))
            for a in range(3)]

    def find_near(self):
        near = [[] for _ in self.tracks]
        segs = [t.segments() for t in self.tracks]
        boxes = []
        for ss in segs:
            boxes.append((tuple(min(p[a] for s in ss for p in s)
                                for a in range(3)),
                          tuple(max(p[a] for s in ss for p in s)
                                for a in range(3))))
        for i in range(len(segs)):
            for j in range(i):
                if box_gap2(boxes[i], boxes[j]) >= D2:
                    continue
                if any(box_gap2(s, t) < D2 for s in segs[i] for t in segs[j]):
                    near[i].append(j)
                    near[j].append(i)
        return near

    def check_tubes(self):
        """Tubes of one ball that do not meet keep their axes more than one
        ball apart. Tubes of two balls keep their axes more than one ball
        radius apart. Returns the two least distances, squared."""
        segs = [t.segments() for t in self.tracks]
        least_own, least_other = 10 ** 9, 10 ** 9
        for ss in segs:
            for i in range(len(ss)):
                for j in range(i):
                    g = box_gap2(ss[i], ss[j])
                    if g > 0:
                        least_own = min(least_own, g)
        for s in segs[0]:
            for j in range(1, len(segs)):
                for t in segs[j]:
                    least_other = min(least_other, box_gap2(s, t))
        return least_own, least_other

    def start_state(self, x):
        reg = self.prog.register[0]
        pos = [None] * len(self.tracks)
        e = self.prog.start[0]
        x0, s, y, z = self.entry[e]
        pos[0] = (x0, y, z)
        left = x0 == 3
        for b in range(1, len(pos)):
            pos[b] = (0 if left else R, PITCH * (b - 1), H)
        for i, copies in enumerate(reg):
            for b in copies:
                if x[i]:
                    pos[b + 1] = (pos[b + 1][0], pos[b + 1][1], 0)
        return tuple(pos)

    def shown(self, pos):
        """The reading rule: the place of the walker says which register is
        shown, the heights of that register's balls say the bits."""
        h = self.prog.ins[self.zone[pos[0]]][2]
        out = []
        for copies in self.prog.register[h]:
            b = copies[0]
            z = pos[b + 1][2]
            assert pos[b + 1][0] in (0, R) and z in (0, H)
            out.append(1 if z == 0 else 0)
        return tuple(out)


# ---------------------------------------------------------------- the check

def explore(block, x, limit, lazy=None):
    """All states that any order of tilts can reach from position x."""
    start = block.start_state(x)
    ids = {start: 0}
    states = [start]
    arcs = []
    queue = deque([0])
    while queue:
        i = queue.popleft()
        s = states[i]
        row = set()
        for d in range(6):
            results = [tilt(block.tracks, block.near, s, d)]
            if lazy is not None:
                results += lazy(block, s, d)
            for t in results:
                if t not in ids:
                    ids[t] = len(states)
                    states.append(t)
                    queue.append(ids[t])
                    if len(states) > limit:
                        raise MemoryError('too many states')
                row.add(ids[t])
        arcs.append(sorted(row))
    return states, arcs


def judge(block, moves, x, limit=400000, lazy=None):
    """Compare the block with the puzzle, from position x.
    Returns (number of states, number of arcs, problems)."""
    states, arcs = explore(block, x, limit, lazy)
    show = [block.shown(s) for s in states]
    problems = []
    back = [[] for _ in states]
    for i, row in enumerate(arcs):
        for j in row:
            if show[i] != show[j]:
                if (show[i], show[j]) not in moves:
                    problems.append(('wrong move', show[i], show[j]))
            else:
                back[j].append(i)
    # from every state, every move of the puzzle must be possible next
    want = {}
    for p, q in moves:
        want.setdefault(p, []).append(q)
    for p in set(show):
        for q in want.get(p, []):
            good = {i for i, row in enumerate(arcs) if show[i] == p
                    and any(show[j] == q for j in row)}
            stack = list(good)
            while stack:
                for i in back[stack.pop()]:
                    if i not in good:
                        good.add(i)
                        stack.append(i)
            lost = sum(1 for i in range(len(states))
                       if show[i] == p and i not in good)
            if lost:
                problems.append(('move lost', p, q, lost))
    seen, stack = {x}, [x]                # positions the puzzle can reach
    while stack:
        for q in want.get(stack.pop(), []):
            if q not in seen:
                seen.add(q)
                stack.append(q)
    if set(show) != seen:
        problems.append(('positions differ', set(show), seen))
    return len(states), sum(map(len, arcs)), problems


def build(n, edges):
    c = circuit_of_graph(n, edges)
    prog = Program(c)
    return c, prog, Block(prog)


def report(name, n, edges, start=0, limit=400000):
    c, prog, block = build(n, edges)
    want = {(tuple((u >> i) & 1 for i in range(n)),
             tuple((v >> i) & 1 for i in range(n))) for u, v in edges}
    assert c.moves() == want
    own, other = block.check_tubes()
    assert own > 25 and other >= 9
    x = tuple((start >> i) & 1 for i in range(n))
    size, arcs, problems = judge(block, want, x, limit)
    balls = len(block.tracks)
    bound = 4 * prog.size + 2 * n + 3
    print(f'{name}: {n} bits, {prog.size} gates, {balls} balls '
          f'(bound {bound}), {len(prog.ins)} places, {size} states, '
          f'{"EXACT" if not problems else problems[:5]}', flush=True)
    assert balls <= bound
    return problems


SMALL = [
    ('one-way step 0>1', 1, [(0, 1)], 0),
    ('two-way step 0=1', 1, [(0, 1), (1, 0)], 0),
    ('one-way ring of three', 2, [(0, 1), (1, 2), (2, 0)], 0),
    ('one-way ring of four', 2, [(0, 1), (1, 2), (2, 3), (3, 0)], 0),
]

if __name__ == '__main__':
    bad = 0
    for name, n, edges, start in SMALL:
        bad += bool(report(name, n, edges, start))
    sys.exit(bad)
