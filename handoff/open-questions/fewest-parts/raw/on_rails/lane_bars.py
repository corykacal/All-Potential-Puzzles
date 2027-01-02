"""Three bars for every puzzle on n states with fewer than n places for large n: see research/bars/lane_bars.md.

machine(edges, n, g) returns the three pair tables and a name for every legal pose. Needs numpy.
Notation: tubes of at most g lanes, x-tubes run along y, y-tubes run along x, z counts the layers.
"""
from collections import defaultdict
from itertools import product
import numpy as np

BLOCK = 't', 's', 'r', 'a', 'm', 'b', 'c', 'g'                  # one block of the switchboard


# ---------------------------------------------------------------- stars
def stars(n, edges, g, most):
    """Cover the puzzle. Returns x-tubes, y-tubes as (medium, lanes) and the states without a tube."""
    near = [set() for _ in range(n)]
    for a, b in edges:
        near[a].add(b)
        near[b].add(a)

    def greedy(pool):
        left, chosen = set(range(n)), []
        while True:
            c = max(pool-set(chosen), key=lambda v: (len(near[v] & left), -v), default=None)
            if c is None or len(near[c] & left) < g:
                return chosen, left
            chosen.append(c)
            left -= near[c]
    cx, freex = greedy(set(range(n)))
    cy, freey = greedy(set(range(n))-set(cx))
    single = [v for v in sorted(freex-set(cx)-set(cy)) if len(near[v]) > most]
    centre = set(cx) | set(cy) | set(single)

    def tubes(chosen, free):
        out, left = [], set(range(n))-free-centre
        for c in chosen:
            lanes = sorted(near[c] & left)
            left -= near[c]
            out += [(c, lanes[i:i+g]) for i in range(0, max(1, len(lanes)), g)]
        return out
    xt = tubes(cx, freex)+[(v, []) for v in cy+single]
    yt = tubes(cy, freex | freey)+[(v, []) for v in cx+single]
    return xt, yt, sorted(freex-centre)


# ---------------------------------------------------------------- routing of wires
def benes(perm):
    """Stages (offset, flips): the thing at p goes to p or p^offset, in the end from p to perm[p]."""
    size = len(perm)
    if size == 1:
        return []
    half = size//2
    if half == 1:
        return [(1, [perm[0] == 1]*2)]
    back = [perm.index(p) for p in range(size)]
    side = [None]*size                                          # upper or lower half in the middle
    for start in range(size):
        p = start
        while side[p] is None:
            side[p] = 0
            other = back[perm[p] ^ half]
            side[other] = 1
            p = other ^ half
    first = [bool(side[p]) != (p >= half) for p in range(size)]
    inner = [[None]*half, [None]*half]
    last = [False]*size
    for p in range(size):
        inner[side[p]][p % half] = perm[p] % half
        last[perm[p] % half+half*side[p]] = bool(side[p]) != (perm[p] >= half)
    up, low = benes(inner[0]), benes(inner[1])
    return [(half, first)]+[(o, f+f2) for (o, f), (_, f2) in zip(up, low)]+[(half, last)]


def three_phases(goal, na, nb):
    """goal[i, j] = (i2, j2), a permutation. Returns row, column and row permutations (Koenig)."""
    to = defaultdict(list)                                      # from row j to row j2
    for (i, j), (i2, j2) in goal.items():
        to[j, j2].append((i, j))
    one, two, three = ({}, {}, {})
    for k in range(na):                                         # a perfect matching of rows with rows
        match = {}

        def grow(j, seen):
            for j2 in range(nb):
                if to[j, j2] and j2 not in seen:
                    seen.add(j2)
                    if j2 not in match or grow(match[j2], seen):
                        match[j2] = j
                        return True
            return False
        for j in range(nb):
            assert grow(j, set())
        for j2, j in match.items():
            i, _ = to[j, j2].pop()
            one[i, j] = k
            two[k, j] = j2
            three[k, j2] = goal[i, j][0]
    return one, two, three


# ---------------------------------------------------------------- the machine
class Machine:
    def __init__(self, n, edges, g, most=None, tubes=None, fewest=1):
        self.n, self.g = n, g
        self.edges = edges = {tuple(sorted(e)) for e in edges}
        self.h = 4*g+5
        self.most = most or 2*g*g+g
        xt, yt, rest = tubes or stars(n, edges, g, self.most)
        self.xt, self.yt, self.rest = xt, yt, rest
        self.plan(fewest)
        self.rulers()
        self.contacts()
        self.slices()
        A, B, C = self.A, np.array(self.by).T, np.array(self.cx).T
        self.B, self.C = B, C
        self.size = A.shape+(B.shape[1],)

    # ---- which posts are needed
    def plan(self, fewest):
        xt, yt, g = self.xt, self.yt, self.g
        xcopy, ycopy = defaultdict(list), defaultdict(list)
        for u, (p, lanes) in enumerate(xt):
            for a in [p]+lanes:
                xcopy[a].append(u)
        for v, (p, lanes) in enumerate(yt):
            for a in [p]+lanes:
                ycopy[a].append(v)
        self.skins = {tuple(sorted((p, a))) for p, lanes in xt+yt for a in lanes}
        assert len(self.skins) == sum(len(lanes) for _, lanes in xt+yt)
        self.need = need = defaultdict(list)
        for a in range(self.n):
            us, vs = xcopy[a], ycopy[a]
            if us and vs:
                assert len(us) == 1 or len(vs) == 1
                for u, v in product(us, vs):
                    need[u, v].append((a, a))
            else:
                assert len(us)+len(vs) <= 1
        sparse = []
        for a, b in sorted(self.edges-self.skins):
            if xcopy[a] and ycopy[b]:
                need[xcopy[a][0], ycopy[b][0]].append((a, b))
            elif xcopy[b] and ycopy[a]:
                need[xcopy[b][0], ycopy[a][0]].append((b, a))
            else:
                sparse.append((a, b))
        self.sparse = sparse
        # free levels: every x-tube has one wire for each. ends: wires of a state without tube
        free = defaultdict(list)                                # tube -> the states it has to show
        groups = defaultdict(list)                              # what is joined at the top
        pairs = []
        for k, (a, b) in enumerate(sparse):
            for s, o in ((a, b), (b, a)):
                if xcopy[s]:
                    u = xcopy[s][0]
                    key = ('edge', k) if xcopy[o] else ('s', o)
                    groups[key].append(('tube', u, len(free[u])))
                    free[u].append(s)
            if not xcopy[a] and not xcopy[b]:
                groups['s', a].append(('pair', len(pairs), 0))
                groups['s', b].append(('pair', len(pairs), 1))
                pairs.append(k)
        for a in self.rest:
            if ('s', a) not in groups:                          # a state without moves
                groups['s', a].append(('pair', len(pairs), 0))
                pairs.append(None)
        self.free, self.pairs = free, pairs
        most = max([fewest, 1]+[len(x) for x in free.values()]+[len(x) for x in groups.values()])
        na = 2
        while na < most:
            na *= 2
        extra = -(-2*len(pairs)//na)
        tx = len(xt)
        nb = 1
        while nb < tx+extra or na*nb < 2*(sum(map(len, groups.values()))+na*(extra > 0))+1:
            nb *= 2
        self.na, self.nb, self.extra = na, nb, extra
        self.rowtube = [v % tx for v in range(nb-extra)]+[None]*extra
        # unused pairs hang on a dead wire
        spare = [('pair', k, 0) for k in range(len(pairs), extra*na//2)]
        used = {w for x in groups.values() for w in x}
        place = {}                                              # wire -> (column, row) at the bottom
        for u in range(tx):
            for f in range(na):
                place['tube', u, f] = (f, u)
        for v in range(tx, nb-extra):
            for f in range(na):
                place['dead', v, f] = (f, v)
        for k in range(extra*na//2):
            for e in (0, 1):
                place['pair', k, e] = (2*(k % (na//2))+e, nb-extra+k//(na//2))
        assert len(set(place.values())) == na*nb == len(place)
        dead = [w for w in place if w not in used and w not in spare]
        if spare:
            hook = next(w for w in dead if w[0] != 'pair')
            dead.remove(hook)
            groups['hang'] = [hook]+spare
        rows = [[] for _ in range(nb)]
        self.tops = []
        self.links = set()                                      # joins at the top, (column, row)
        for key, wires in sorted(groups.items(), key=lambda x: -len(x[1])):
            j = next(j for j in range(nb) if len(rows[j])+len(wires) <= na)
            self.tops.append((key, (len(rows[j]), j)))
            self.links |= {(len(rows[j])+i, j) for i in range(len(wires)-1)}
            rows[j] += wires
        for w in dead:
            next(r for r in rows if len(r) < na).append(w)
        self.goal = {place[w]: (i, j) for j, r in enumerate(rows) for i, w in enumerate(r)}
        assert len(self.goal) == na*nb
        # digits and levels
        self.digits = max([1]+[len(x).bit_length() for x in need.values()])
        self.r = r = -(-(4*g+1)//10)
        self.levels = [(p, q, i) for p in range(r) for q in range(r) for i in range(self.digits) for _ in range(1 << i)]
        if len(self.levels) % 2 == 0:
            self.levels.append(None)                            # the snake has to end at the right side
        self.post = {}
        for (u, v), todo in need.items():
            todo = list(todo)
            for j, level in enumerate(self.levels):
                if level and u % r == level[0] and v % r == level[1] and len(need[u, v]) >> level[2] & 1:
                    self.post[u, v, j] = todo.pop()
            assert not todo

    # ---- rulers
    def rulers(self):
        g, D = self.g, self.digits
        pad = 4*g+8
        zone = lambda e: [('Z', e)]*(4*g+4)
        X = zone(0)+[('g', None)]*pad
        for u in range(len(self.xt)):
            X += [('q', u, i) for i in range(3)]+[('c', u, i) for i in range(5)]+[('k', u, i) for i in range(D)]+[('K', u), ('g', u)]
        X += [('g', None)]*pad+zone(1)+[('e',)]
        self.xmain = len(X)
        for p in range(self.na):
            X += [('w', self.na-1-p), ('e',)]                   # small numbers outside
        self.sx = self.stages(self.na)
        self.sy = self.stages(self.nb)
        self.xset = []
        for s in range(2*len(self.sx)+1):
            self.xset.append(len(X))
            X += [('S', s, m if s else self.na-1-m, t) for m in range(self.na) for t in BLOCK]
        Y = zone(0)+[('g', None)]*pad
        for v in range(len(self.yt)):
            Y += [('q', v, i) for i in range(3)]+[('c', v, i) for i in range(5)]+[('k', v), ('g', v)]
        Y += [('g', None)]*pad
        self.y1 = len(Y)
        Y += zone(1)
        self.y1end = len(Y)
        Y += [('g', None)]*pad
        self.yset = [len(Y)]
        Y += [('S', 0, v, t) for v in range(self.nb) for t in BLOCK]
        Y += [('g', None)]*pad
        self.y3 = len(Y)
        Y += zone(3)
        self.yend = len(Y)
        for s in range(1, len(self.sy)+1):
            self.yset.append(len(Y))
            Y += [('S', s, v, t) for v in range(self.nb) for t in BLOCK]
        self.X, self.Y = X, Y
        self.xat, self.yat = {k: i for i, k in enumerate(X)}, {k: i for i, k in enumerate(Y)}

    @staticmethod
    def stages(size):
        k = size.bit_length()-1
        return [1 << s for s in list(range(k-1, 0, -1))+list(range(k))] if k else []

    # ---- contacts between x and y
    def contacts(self):
        one, two, three = three_phases(self.goal, self.na, self.nb)
        bit = {}                                                # ('x', stage, input, row) or ('y', stage, input, column)
        for j in range(self.nb):
            for ph, part in enumerate((one, three)):
                for s, (off, flip) in enumerate(benes([part[i, j] for i in range(self.na)])):
                    assert off == self.sx[s]
                    for i in range(self.na):
                        bit['x', ph*len(self.sx)+s, i, j] = flip[i]
        for i in range(self.na):
            for s, (off, flip) in enumerate(benes([two[i, j] for j in range(self.nb)])):
                assert off == self.sy[s]
                for j in range(self.nb):
                    bit['y', s, j, i] = flip[j]
        a, b = len(self.sx), len(self.sy)
        joined = self.pairs

        def small(s, t):
            """Types of a column and a row of the switchboard, apart from the settable pairs."""
            if 't' in (s, t):
                return True
            if 'g' in (s, t):
                return False
            return {s, t} not in ({'s'}, {'s', 'r'})

        def board(x, y):
            (_, sx, i, s), (_, sy, j, t) = x, y
            if sx == 0 and sy == 0:                             # the wires arrive here
                if s == 'g' and t == 'm':                       # pairs of neighbours are joined at the bottom
                    return j >= self.nb-self.extra and i % 2 == 1
                if s == 'g' and t == 'b':
                    return True
            if sx == 2*a and sy == b and s == 'g' and t == 'm' and sx:
                return (i, j) in self.links
            if t == 's' and s in 'bc' and sx and sy == (0 if sx <= a else b):
                off = self.sx[(sx-1) % a]
                return not bit['x', sx-1, i, j] if s == 'b' else bool(bit['x', sx-1, i ^ off, j])
            if s == 's' and t in 'bc' and sy and sx == a:
                off = self.sy[sy-1]
                return not bit['y', sy-1, j, i] if t == 'b' else bool(bit['y', sy-1, j ^ off, i])
            return small(s, t)

        def main(x, y):
            a_, b_ = x[0], y[0]
            if 'Z' in (a_, b_):
                return a_ in 'qc' or b_ in 'qc' if a_ != b_ else False
            if 'c' in (a_, b_):
                return True
            if a_ == 'k' and b_ == 'k':
                return len(self.need.get((x[1], y[1]), ())) >> x[2] & 1 == 1
            return {a_, b_} == {'q', 'g'}

        def rule(x, y):
            a_, b_ = x[0], y[0]
            if a_ == 'e':
                return b_ == 'S' and y[1] == 0 and y[3] in 'ra'
            if a_ == 'w':
                return b_ == 'S' and y[1] == 0 and y[3] in 'ra'
            if a_ == 'S':
                if b_ == 'S':
                    return board(x, y)
                return x[3] == 't' and (b_ == 'g' or y == ('Z', 3))
            if b_ == 'S':
                if y[1]:
                    return False
                t, v = y[3], y[2]
                if a_ == 'c':
                    return True
                if a_ == 'q':
                    return t not in 'rm'
                if a_ == 'K':
                    return t == 'a' or t == 'm' and self.rowtube[v] == x[1]
                if a_ == 'k':
                    return t == 'a'
                return t in 'ra'                                # zones and gaps
            return main(x, y)
        self.A = np.array([[bool(rule(x, y)) for y in self.Y] for x in self.X], bool)

    # ---- slices from below to above
    def slices(self):
        X, Y, h, na = self.X, self.Y, self.h, self.na
        self.cx, self.by = [], []
        ix = lambda f: np.array([bool(f(k)) for k in X])
        iy = lambda f: np.array([bool(f(k)) for k in Y])

        def add(c, b, times=1):
            self.cx += [c]*times
            self.by += [b]*times
            return len(self.cx)-times
        L, total = len(self.levels), len(self.levels)+na
        xr, yr = np.arange(len(X)), np.arange(len(Y))
        tube, trunk = ix(lambda k: k[0] in 'qckK'), ix(lambda k: k[0] == 'q')
        zx = [ix(lambda k: k == ('Z', e)) for e in (0, 1)]
        zy = {e: iy(lambda k: k == ('Z', e)) for e in (0, 1, 3)}
        ytube, ytrunk = iy(lambda k: k[0] in 'qck'), iy(lambda k: k[0] == 'q')
        nox, noy = np.zeros(len(X), bool), np.zeros(len(Y), bool)
        wire = [ix(lambda k: k[0] == 'w' and k[1] < f) for f in range(na+1)]
        rows = lambda s, types: iy(lambda k: k[0] == 'S' and k[1] in s and k[3] in types)
        cols = lambda s, types: ix(lambda k: k[0] == 'S' and k[1] in s and k[3] in types)
        self.xl, self.mid, self.yl, self.mid2 = [], [], [], []
        # which end zone a snake uses after layer j
        self.xturn = lambda j: (1 if j % 2 == 0 else 0) if j < L else (3 if (j-L) % 2 == 0 else 1)
        self.yturn = lambda j: 1 if j % 2 == 0 else 0
        for j in range(total):
            free = j-L
            goes = zy[self.xturn(j)] if j+1 < total else noy
            ypass = zx[self.yturn(j-1)] if 0 < j < L else nox
            ynext = zx[self.yturn(j)] if j+1 < L else nox
            if free < 0:
                level = self.levels[j]
                self.xl.append(add(tube | ypass, yr < self.y1end, h))
                knob = ix(lambda k: level and k[0] == 'k' and k[2] == level[2] and k[1] % self.r == level[0])
                yknob = iy(lambda k: level and k[0] == 'k' and k[1] % self.r == level[1])
                self.mid.append(add(trunk | knob | ypass, ytrunk | yknob | goes))
                self.yl.append(add(xr < self.xmain-1, ytube | goes, h))
                self.mid2.append(add(trunk | ynext, ytrunk*(j+1 < L) | goes))
            else:
                self.xl.append(add(tube | wire[free], (yr >= self.y1) & (yr < self.yend), h))
                self.mid.append(add(trunk | ix(lambda k: k[0] == 'K') | wire[free], rows({0}, 'rm') | goes))
                end = self.xat['w', free]
                self.yl.append(add((xr >= 0) & (xr <= end) | wire[free], rows({0}, 'ram') | goes, h))
                self.mid2.append(add((trunk if j+1 < total else nox) | wire[free+1], rows({0}, 'r') | goes))
        # the wires move out, the outer ones first
        r0 = lambda f: ix(lambda k: k[0] == 'S' and k[1] == 0 and k[3] == 'r' and k[2] < f)
        for f in range(na):
            go = (xr >= self.xat['w', f]) & (xr <= self.xat['S', 0, f, 'r'])
            add(go | wire[na] & ~wire[f] | r0(f), rows({0}, 'ramb'))
            add(wire[na] & ~wire[f+1] | r0(f+1), rows({0}, 'r'))
        whole = lambda s: cols({s}, BLOCK)
        self.pairlevel = add(whole(0), rows({0}, 'ram'))         # pairs of neighbours
        add(cols({0}, 'r'), rows({0}, 'r'))

        def move(inp, out, size, offs, this, that, line, flip):
            """One stage of the switchboard. this: table of the moving direction, that: the other one."""
            one = lambda t, s, i: np.array([k == ('S', s, i, t) for k in (X if not flip else Y)])
            put = (lambda p, q: add(p, q)) if not flip else (lambda p, q: add(q, p))
            wires = this({inp, out}, 'r')
            lo = self.xset if not flip else self.yset
            span = np.zeros(len(wires), bool)
            span[lo[inp]:lo[out]+8*size] = True
            for i in range(size):
                put(wires | one('a', inp, i), that({line}, 'rst'))
                put(span, that({line}, 'rat'))
                put(wires | one('b', out, i) | one('c', out, i ^ offs), that({line}, 'rst'))
                put(wires, that({line}, 'r'))
        a, b = len(self.sx), len(self.sy)
        for s in range(a):
            move(s, s+1, na, self.sx[s], cols, rows, 0, False)
        for s in range(b):
            move(s, s+1, self.nb, self.sy[s], rows, cols, a, True)
        for s in range(a):
            move(a+s, a+s+1, na, self.sx[s], cols, rows, b, False)
        add(whole(2*a), rows({b}, 'ram'))

    # ---- names of all poses
    def names(self):
        g, h = self.g, self.h
        legal = self.A[:, :, None] & self.B[None] & self.C[:, None]
        label = np.zeros(legal.shape, np.int32)
        names, ids = [None], {}

        def name(x):
            if x not in ids:
                ids[x] = len(names)
                names.append(x)
            return ids[x]
        L, total = len(self.levels), len(self.levels)+self.na
        high = lambda m, front: 4*m if front else 4*(g+1-m)

        def lanes(box, z, lo, hi, moves, holes, side):
            """Draw the lanes of one tooth between lo and hi. moves: start of the changes, place of the return. side 1 top, -1 bottom.
            All lanes begin and end at the back."""
            at = {m: [False, lo] for m in range(1, g+1)}
            state = 0 if side == 1 else g

            def run(m, t):
                front, t0 = at[m]
                box[7 if front else slice(0, 4), t0:t+1, z+high(m, front)] = m

            def cross(m, t):
                run(m, t)
                front = at[m][0]
                for f in (False, True):
                    span = slice(z+high(m, f), z+h) if side == 1 else slice(z, z+high(m, f)+1)
                    box[7 if f else slice(0, 4), t, span] = m
                box[:, t, z+h-1 if side == 1 else z] = m
                at[m] = [not front, t]

            def to(goal, t):
                nonlocal state
                while state != goal:
                    up = goal > state
                    cross(state+1 if up else state, t)
                    state += 1 if up else -1
                    t += 4
                return t
            t = moves[0]
            for (p0, p1), m in sorted(holes.items()):
                if m is None:                                   # the medium is shown, no lane may cross here
                    assert t <= p0
                    t = p1+4
                    continue
                assert to(m if side == 1 else m-1, t) <= p0 and at[m][0]
                span = slice(z+high(m, True), z+h) if side == 1 else slice(z, z+high(m, True)+1)
                box[7, p0:p1+1, span] = m
                t = p1+4
            assert to(0 if side == 1 else g, moves[1]) <= hi+1
            for m in at:
                run(m, hi)

        def snake(length, teeth, side, first):
            """teeth: (bottom of the layer, (lo, hi), moves, holes, turn) with turn = (kind, zone edge) or None."""
            Z = legal.shape[2]
            box = np.zeros((8, length, Z), np.int16)
            order = list(range(g))                              # order[m-1] is the lane with number m in this tooth
            came = None
            for k, (z, (lo, hi), moves, holes, turn) in enumerate(teeth):
                part = np.zeros_like(box[:, :, z:z+h])
                lanes(part, 0, lo, hi, moves, {p: None if m is None else order.index(m)+1 for p, m in holes.items()}, side)
                for m in range(1, g+1):
                    z0 = high(m, False)
                    if came:                                    # (column by old number)
                        col = came[order[m-1]]
                        part[0, min(col, lo if col < lo else hi):max(col, lo if col < lo else hi)+1, z0] = m
                        part[0, col, :z0+1] = m
                    if turn:
                        edge, d = turn[1:]
                        col = edge+4*m*d
                        part[0, min(col, hi if d > 0 else lo):max(col, hi if d > 0 else lo)+1, z0] = m
                        part[0, col, z0:] = m
                real = np.concatenate([[0], np.array(order)+1])
                box[:, :, z:z+h] = real[part]
                if turn:
                    came = {order[m-1]: turn[1]+4*m*turn[2] for m in range(1, g+1)}
                    for a, col in came.items():
                        box[0, col, z+h:teeth[k+1][0]] = a+1
                    if turn[0] == 'U':
                        order.reverse()
                else:
                    came = None
            near = np.pad(box, 1)
            wide = np.zeros_like(box)
            for a, b, c in product(range(3), repeat=3):
                wide = np.maximum(wide, near[a:a+8, b:b+length, c:c+Z])
            return box, wide

        def write(u, tube, box, wide, across, kind):
            """Names of one tube. across: the slices and lanes that belong to it."""
            medium, members = tube
            out = np.full(box.shape, name(('s', medium)), np.int32)
            for i, a in enumerate(members):
                out[wide == i+1] = name((('s', a), ('s', medium), kind))
                out[box == i+1] = name(('s', a))
            return out
        pad = 4*g+8
        zl = 4*g+4
        X, Y = self.X, self.Y
        # x-tubes
        for u, tube in enumerate(self.xt):
            teeth = []
            for j in range(total):
                free = j-L
                if free < 0:
                    lo, hi = zl, self.y1-1
                    moves = lo+4, hi-4*g-2
                    holes = {(self.yat['c', v, 4], self.yat['k', v]): self.post[u, v, j][0] for v in range(len(self.yt)) if (u, v, j) in self.post}
                else:
                    lo, hi = self.y1end, self.y3-1
                    moves = lo+4, hi-4*g-2
                    holes = {}
                    if free < len(self.free[u]):
                        holes = {(self.yat['S', 0, u, 'a'], self.yat['S', 0, u, 'm']): self.free[u][free]}
                holes = {p: tube[1].index(a) if a in tube[1] else None for p, a in holes.items()}
                turn = None
                if j+1 < total:
                    e = self.xturn(j)
                    turn = {1: ('U' if free >= 0 else 'U', self.y1-1, 1), 0: ('U', zl, -1), 3: ('U', self.y3-1, 1)}[e]
                    if free < 0 and j+1 == L:
                        turn = ('S', self.y1-1, 1)
                    elif free >= 0 and e == 1:
                        turn = ('U', self.y1end, -1)
                teeth.append((self.xl[j], (lo, hi), moves, holes, turn))
            box, wide = snake(len(Y), teeth, 1, None)
            out = write(u, tube, box, wide, None, 'x')
            x = self.xat['q', u, 0]
            own = np.zeros(legal.shape[1:], bool)
            for j in range(total):
                own[:, self.xl[j]:self.xl[j]+h] = True
                if j+1 < total:
                    e = self.xturn(j)
                    a = {0: 0, 1: self.y1, 3: self.y3}[e]
                    own[a:a+zl, self.xl[j]:self.xl[j+1]] = True
            for i in range(8+self.digits+1):
                part = legal[x+i] & own
                label[x+i][part] = out[min(i, 7)][part]
        for v, tube in enumerate(self.yt):
            teeth = []
            lo, hi = zl, self.xmain-1-zl-1
            for j in range(L):
                holes = {}
                for u in range(len(self.xt)):
                    if (u, v, j) in self.post:
                        b = self.post[u, v, j][1]
                        holes[(self.xat['k', u, self.levels[j][2]],)*2] = tube[1].index(b) if b in tube[1] else None
                turn = None if j+1 == L else ('U', hi, 1) if self.yturn(j) else ('U', zl, -1)
                teeth.append((self.yl[j], (lo, hi), (lo+4, hi-4*g-2), holes, turn))
            box, wide = snake(len(X), teeth, -1, None)
            out = write(v, tube, box, wide, None, 'y')
            y = self.yat['q', v, 0]
            own = np.zeros((len(X), legal.shape[2]), bool)
            for j in range(L):
                own[:, self.yl[j]:self.yl[j]+h] = True
                if j+1 < L:
                    a = self.xmain-1-zl if self.yturn(j) else 0
                    own[a:a+zl, self.yl[j]:self.yl[j+1]] = True
            for i in range(9):
                part = legal[:, y+i] & own
                label[:, y+i][part] = out[min(i, 7)][part]
        for (u, v, j), (a, b) in self.post.items():
            p = self.xat['k', u, self.levels[j][2]], self.yat['k', v], self.mid[j]
            assert legal[p] and not label[p]
            label[p] = name(('s', a)) if a == b else name((('s', a), ('s', b), 'post'))
        self.nets(legal, label, name)
        return legal, label, names

    def nets(self, legal, label, name):
        """The wires: every piece outside the tubes gets its name from the posts that it touches."""
        rest = legal & (label == 0)
        K = {}
        for v, u in enumerate(self.rowtube):
            if u is not None:
                for f in range(self.na):
                    p = self.xat['K', u], self.yat['S', 0, v, 'm'], self.mid[len(self.levels)+f]
                    assert rest[p]
                    rest[p] = False
                    K[p] = u, v, f
        half = self.na//2
        for p, k in enumerate(self.pairs):                      # a move between two states without tubes is one pose
            if k is not None:
                i, j = 2*(p % half)+1, self.nb-self.extra+p//half
                cut = self.xat['S', 0, i, 'g'], self.yat['S', 0, j, 'm'], self.pairlevel
                assert rest[cut]
                rest[cut] = False
                a, b = self.sparse[k]
                label[cut] = name((('s', a), ('s', b), 'wire'))
        sh = rest.shape
        flat = np.pad(rest, 1).ravel()
        s2, s1 = sh[2]+2, (sh[1]+2)*(sh[2]+2)
        todo = set(np.flatnonzero(flat).tolist())
        key = lambda p: (p[0]+1)*s1+(p[1]+1)*s2+p[2]+1
        owner = {}
        pieces = []
        while todo:
            p = todo.pop()
            piece = [p]
            for q in piece:
                for d in (1, -1, s2, -s2, s1, -s1):
                    if q+d in todo:
                        todo.discard(q+d)
                        piece.append(q+d)
            for q in piece:
                owner[q] = len(pieces)
            pieces.append(piece)
        touch = defaultdict(list)
        for p, (u, v, f) in K.items():
            touch[owner[key((p[0], p[1], p[2]+1))]].append(p)
        ends = {}                                               # states without tube: a wire at the top
        plan = {}
        last = sh[2]-1
        b = len(self.sy)
        for kind, (i, j) in self.tops:
            if kind == 'hang':
                continue
            p = self.xat['S', 2*len(self.sx), i, 'r'], self.yat['S', b, j, 'r'], last
            plan[owner[key(p)]] = kind
        for k, piece in enumerate(pieces):
            posts = touch[k]
            kind = plan.get(k)
            below = [(p, int(label[p[0], p[1], p[2]-1])) for p in posts]
            if kind and kind[0] == 's':
                mine = name(kind)
                for p, l in below:
                    u, v, f = K[p]
                    a = self.free[u][f]
                    label[p] = name((('s', a), kind, 'wire'))
            elif kind and kind[0] == 'edge':
                a, c = self.sparse[kind[1]]
                mine = name((('s', a), ('s', c), 'wire'))
                for p, _ in below:
                    label[p] = mine
            else:
                assert len(below) == 1, (len(below), kind)
                mine = below[0][1]
                label[below[0][0]] = mine
            idx = np.array(piece)
            label[idx//s1-1, idx % s1//s2-1, idx % s2-1] = mine
