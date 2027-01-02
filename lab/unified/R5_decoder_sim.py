#!/usr/bin/env python3
"""R5 referee check 3: adversarial simulation of the controller decoder of A1, Theorem 2.

Setting.  K is a 2-complex of commands, Q its control complex (one vertex *, one loop per
command, one 2-cell per 2-cell of K).  A 2-cell with m sides is a flat cylinder of
circumference m and height H = m/4 + 1 with a cone on top, cap height h = m/4.
A hidden play gives a path kK in K from v to w.  The controller shows a path kQ in Q that
is only uniformly eps-close to lambda(kK).  Here kQ is made from kK by adding
  * jitter inside the cells, and
  * at moments when kK is within eps/2 of the 1-skeleton, side trips of size < eps into
    ANY loop end or ANY sheet of ANY 2-cell of Q touching the nearby point of the
    1-skeleton;
  * shadow runs: while kK follows edges of K, kQ crawls at height < eps inside a sheet of
    a 2-cell of Q that need not be present at the hidden state, for as long as the letters
    agree, possibly more than once round that 2-cell.
These are the trips that a wrong decoder would read as evidence.

The decoder sees kQ only.  Checks for every sample:
  1. the decoded reduced word W is legal from v and ends at w (v and w are hidden);
  2. W is in the class of kK, tested with an invariant computed from kK independently
     (complete for the examples listed: simply connected K, torus, annulus, projective
     plane, and a grid with one hole);
  3. |W| <= length(kQ), and the same with K in place of Q (Theorem 1).
It also reports the smallest value of length - |W| seen, to show that the bound is sharp.

With a second argument the decoder is weakened on purpose, to test the detector:
  cap0   every visit to an open 2-cell is replaced by the shortest arc,
  cap8   the cap height is m/8 instead of m/4,
  nocap  nothing is replaced, cap visits are projected along the cone;
  long   cap visits are replaced by the longer arc.
(cap8 is expected to pass: on the flat cylinder every path is at least as long as the arc
between its feet, so any cap height between eps and H gives a correct decoder.)

Usage: python3 -B R5_decoder_sim.py [samples per example] [cap0|cap8|nocap|long]
"""
import math
import random
import sys

EPS = 0.02
MODE = None


class Complex:
    def __init__(self, n, edges, cells):
        self.n, self.edges, self.cells = n, edges, cells
        self.out = [dict() for _ in range(n)]
        self.inn = [dict() for _ in range(n)]
        for e, (s, d, c) in edges.items():
            assert c not in self.out[s] and c not in self.inn[d], 'not a partial injection'
            self.out[s][c] = e
            self.inn[d][c] = e
        self.cmds = sorted({c for *_, c in edges.values()})
        for w in cells:
            # closed walk
            p = None
            for e, sg in w:
                s, d, _ = edges[e]
                a, b = (s, d) if sg > 0 else (d, s)
                assert p is None or p == a
                p = b
            e, sg = w[0]
            assert p == (edges[e][0] if sg > 0 else edges[e][1])
        # sheets of cells along every edge of K and every loop of Q
        self.sheetK, self.sheetQ = {}, {}
        for k, w in enumerate(cells):
            for i, (e, sg) in enumerate(w):
                self.sheetK.setdefault(e, []).append((k, i, sg))
                self.sheetQ.setdefault(edges[e][2], []).append((k, i, sg))

    def word_from(self, v, W):
        for c, sg in W:
            t = self.out[v] if sg > 0 else self.inn[v]
            if c not in t:
                return None
            e = self.edges[t[c]]
            v = e[1] if sg > 0 else e[0]
        return v


# ---- paths are lists of events; positions on the 1-skeleton are (edge or loop, x) ----
# A path is stored as a list of pieces:
#   ('along', edge, x0, x1)                     move on the 1-skeleton
#   ('cell', k, [(u,y), ...])                   stay in the closed model disc of cell k,
#                                               first and last y are 0 (feet), u is a real
#                                               lift of the circle coordinate mod m;
#                                               y = H + leg means the apex of the cone.

def foot_to_edge(C, k, u):
    w = C.cells[k]
    m = len(w)
    u %= m
    i = min(int(u), m-1)
    x = u-i
    e, sg = w[i]
    return e, (x if sg > 0 else 1-x)


def edge_to_feet(C, e, x):
    """all (k,u) with foot at the point x of edge e of K"""
    out = []
    for k, i, sg in C.sheetK.get(e, []):
        out.append((k, i+(x if sg > 0 else 1-x)))
    return out


def random_play(C, rng, steps):
    """A random path in K between vertices, with deep and shallow visits to cells."""
    v = rng.randrange(C.n)
    start = v
    path = []
    pos = None                       # None at the vertex v, else (edge, x)
    k_moves = 0
    while k_moves < steps or pos is not None:
        k_moves += 1
        finishing = k_moves >= steps
        if pos is None:
            inc = [(e, 0.0) for e in C.out[v].values()]+[(e, 1.0) for e in C.inn[v].values()]
            if not inc:
                break
            e, x = rng.choice(inc)
            pos = (e, x)
        e, x = pos
        feet = edge_to_feet(C, e, x)
        r = rng.random()
        if rng.random() < 0.15:      # run along a 2-cell boundary of Q as far as K allows
            k = rng.randrange(len(C.cells))
            word = [(C.edges[f][2], sg) for f, sg in C.cells[k]]
            s0 = rng.randrange(len(word))
            word = (word[s0:]+word[:s0])*2
            if rng.random() < 0.5:
                word = [(c, -q) for c, q in reversed(word)]
            if x in (0.0, 1.0):
                v = C.edges[e][0] if x == 0.0 else C.edges[e][1]
                for c, q in word[:rng.randrange(1, len(word)+1)]:
                    t = C.out[v] if q > 0 else C.inn[v]
                    if c not in t:
                        break
                    f = t[c]
                    path.append(('along', f, 0.0, 1.0) if q > 0 else ('along', f, 1.0, 0.0))
                    v = C.edges[f][1] if q > 0 else C.edges[f][0]
                pos = None
                continue
        if feet and r < 0.6 and not (finishing and k_moves > steps+50):
            k, u = rng.choice(feet)
            m = len(C.cells[k])
            h, H = m/4, m/4+1
            leg = 1.0
            pts = [(u, 0.0)]
            mode = rng.random()
            if mode < 0.08:          # crawl just above the boundary, possibly far around
                u2 = u+rng.uniform(-1.2*m, 1.2*m)
                pts += [(u, EPS/4), (u2, EPS/4), (u2, 0.0)]
            elif mode < 0.25:        # just below the cap, possibly far around
                top = h*(1-rng.choice([1e-3, 0.05, 0.3]))
                u2 = u+rng.uniform(-1.2*m, 1.2*m)
                pts += [(u, top), (u2, top), (u2, 0.0)]
            elif mode < 0.5:         # just reaches the cap
                top = h*(1+rng.choice([1e-6, 0.01, 0.1]))
                um = u+rng.uniform(-m/2, m/2)*rng.random()
                u2 = um+rng.uniform(-m/2, m/2)*rng.random()
                pts += [(um, top), (u2, 0.0)]
            elif mode < 0.75:        # over the apex
                u2 = u+rng.uniform(-m/2, m/2)
                pts += [(u, H), (u, H+leg), (u2, H+leg), (u2, H), (u2, 0.0)]
            else:                    # wander, several touches of the cap
                uu, y = u, 0.0
                for _ in range(rng.randrange(1, 6)):
                    uu += rng.uniform(-1, 1)
                    y = rng.uniform(0.02, H)
                    pts.append((uu, y))
                pts.append((uu+rng.uniform(-0.3, 0.3), 0.0))
            # sometimes leave at a corner, sometimes at a generic point
            if rng.random() < 0.3:
                u2 = float(round(pts[-1][0]))
                if len(pts) > 2 and pts[-2][1] == pts[-1][1]:
                    pass
                pts[-1] = (u2, 0.0)
            path.append(('cell', k, pts))
            e, x = foot_to_edge(C, k, pts[-1][0])
            pos = (e, x)
        else:
            y = rng.choice([0.0, 1.0]) if (finishing or rng.random() < 0.7) else rng.random()
            path.append(('along', e, x, y))
            pos = (e, y)
        e, x = pos
        if x in (0.0, 1.0):
            v = C.edges[e][0] if x == 0.0 else C.edges[e][1]
            pos = None
    return start, v, path


def seg_len(p, q, H):
    (u0, y0), (u1, y1) = p, q
    if y0 > H and y1 > H:
        return 0.0                   # only used for turning at the apex
    return math.hypot(u1-u0, y1-y0)


def length(C, path):
    t = 0.0
    for pc in path:
        if pc[0] == 'along':
            t += abs(pc[3]-pc[2])
        else:
            m = len(C.cells[pc[1]])
            H = m/4+1
            t += sum(seg_len(a, b, H) for a, b in zip(pc[2], pc[2][1:]))
    return t


def decode(C, path, name):
    """The rule of A1: replaced intervals -> shortest boundary arc, otherwise project.
    Returns the walk in the 1-skeleton as moves (loop, x0, x1); `name` maps an edge of the
    1-skeleton to its label (identity for K, command for Q)."""
    beta = []

    def boundary(k, u0, u1):
        w = C.cells[k]
        m = len(w)
        # split [u0,u1] at integers
        sgn = 1 if u1 >= u0 else -1
        a = u0
        while (u1-a)*sgn > 1e-15:
            nxt = math.floor(a+1) if sgn > 0 else math.ceil(a-1)
            b = min(nxt, u1) if sgn > 0 else max(nxt, u1)
            i = math.floor((a+b)/2)
            e, sg = w[i % m]
            xa, xb = a-i, b-i
            if sg < 0:
                xa, xb = 1-xa, 1-xb
            beta.append((name(e), xa, xb))
            a = b
    for pc in path:
        if pc[0] == 'along':
            beta.append((name(pc[1]), pc[2], pc[3]))
            continue
        k, pts = pc[1], pc[2]
        m = len(C.cells[k])
        h = {None: m/4, 'cap0': 0.0, 'cap8': m/8, 'nocap': 1e9, 'long': m/4}[MODE]
        # split at interior returns to height zero: each open excursion separately
        runs, cur = [], [pts[0]]
        for p in pts[1:]:
            cur.append(p)
            if p[1] == 0.0:
                runs.append(cur)
                cur = [p]
        assert len(cur) == 1
        for run in runs:
            if max(y for _, y in run) >= h:
                u0, u1 = run[0][0], run[-1][0]
                d = (u1-u0) % m
                if d > m/2:
                    d -= m
                if MODE == 'long' and d:
                    d += -m if d > 0 else m
                boundary(k, u0, u0+d)
            else:
                for a, b in zip(run, run[1:]):
                    boundary(k, a[0], b[0])
    return beta


def reduce_moves(beta):
    """Reduced word of a path in the graph that starts and ends at vertices."""
    out = []

    def push(l):
        if out and out[-1][0] == l[0] and out[-1][1] == -l[1]:
            out.pop()
        else:
            out.append(l)
    cur = None        # (label, entry end, x)
    for lab, a, b in beta:
        if cur is None:
            assert min(abs(a), abs(a-1)) < 1e-9, ('start', lab, a)
            a = round(a)
            cur = (lab, a, a)
        else:
            if cur[0] != lab:
                # may only change loop at a vertex
                raise AssertionError('loop change away from the vertex')
            assert abs(cur[2]-a) < 1e-9, 'jump'
        end = b
        if min(abs(end), abs(end-1)) < 1e-9:
            end = round(end)
            if cur[1] != end:
                push((lab, 1 if end == 1 else -1))
            cur = None
        else:
            cur = (lab, cur[1], end)
    assert cur is None
    return out


def perturb(C, path, rng, eps):
    """A path in Q within eps of lambda(path)."""
    cmd = lambda e: C.edges[e][2]
    out = []

    def side_trip(c, x):
        """From the point x of loop c: a small trip into any neighbouring sheet or loop."""
        d = eps/4*rng.random()
        trips = []
        near0, near1 = x < eps/4, x > 1-eps/4
        if near0 or near1:
            # walk to *, then into any loop end or any corner of any cell, and back
            v = 0.0 if near0 else 1.0
            trips.append(('along', c, x, v))
            r = rng.random()
            if r < 0.5:
                c2 = rng.choice(C.cmds)
                v2 = rng.choice([0.0, 1.0])
                x2 = v2+d if v2 == 0.0 else v2-d
                trips += [('along', c2, v2, x2), ('along', c2, x2, v2)]
            else:
                k = rng.randrange(len(C.cells)) if C.cells else None
                if k is not None:
                    u = float(rng.randrange(len(C.cells[k])))
                    # up, sideways and down near a corner, feet on both sides of the corner
                    u1, u2 = u+rng.uniform(-d, d), u+rng.uniform(-d, d)
                    trips += [('cell', k, [(u, 0.0), (u1, d), (u2, d), (u, 0.0)])]
            trips.append(('along', c, v, x))
        else:
            sh = C.sheetQ.get(c, [])
            if sh:
                k, i, sg = rng.choice(sh)
                u = i+(x if sg > 0 else 1-x)
                u1 = u+rng.uniform(-d, d)
                lo, hi = math.floor(u), math.floor(u)+1
                u1 = min(max(u1, lo+1e-6), hi-1e-6)
                e1, x1 = foot_to_edge(C, k, u1)
                trips += [('cell', k, [(u, 0.0), (u, d), (u1, d), (u1, 0.0)]), ('along', c, x1, x)]
        return trips
    def shadow(i):
        """Longest crawl of kQ in one random sheet following path[i:], all 'along'."""
        e, a, b = path[i][1:]
        sh = C.sheetQ.get(cmd(e), [])
        if not sh:
            return None
        k, j, sg = rng.choice(sh)
        w = C.cells[k]
        m = len(w)
        u = j+(a if sg > 0 else 1-a)
        us = [u]
        n = 0
        while i+n < len(path) and path[i+n][0] == 'along':
            e, a, b = path[i+n][1:]
            # candidate letters whose closed interval contains u
            cand = {math.floor(u)} | ({int(round(u)), int(round(u))-1} if abs(u-round(u)) < 1e-12 else set())
            ok = None
            for q in cand:
                f, s2 = w[q % m]
                if cmd(f) == cmd(e):
                    x = (u-q) if s2 > 0 else 1-(u-q)
                    if abs(x-a) < 1e-9:
                        ok = q+(b if s2 > 0 else 1-b)
                        break
            if ok is None:
                break
            u = ok
            us.append(u)
            n += 1
        if n == 0:
            return None
        d = EPS/4*rng.uniform(0.2, 1)
        return n, ('cell', k, [(us[0], 0.0)]+[(x, d) for x in us]+[(us[-1], 0.0)])
    i = 0
    while i < len(path):
        pc = path[i]
        if pc[0] == 'along' and rng.random() < 0.5:
            r = shadow(i)
            if r:
                out.append(r[1])
                i += r[0]
                continue
        i += 1
        if pc[0] == 'along':
            e, a, b = pc[1:]
            c = cmd(e)
            stops = sorted([a, b]+[rng.uniform(min(a, b), max(a, b)) for _ in range(2)], reverse=b < a)
            stops[0], stops[-1] = a, b
            for p, q in zip(stops, stops[1:]):
                if rng.random() < 0.5:
                    out += side_trip(c, p)
                out.append(('along', c, p, q))
            if rng.random() < 0.5:
                out += side_trip(c, b)
        else:
            k, pts = pc[1], pc[2]
            m = len(C.cells[k])
            H = m/4+1
            new = [pts[0]]
            for (u, y) in pts[1:-1]:
                if y >= H:
                    new.append((u, y))
                elif y > eps:
                    j = (u+rng.uniform(-eps/2, eps/2), min(H, y+rng.uniform(-eps/2, eps/2)))
                    new.append(j)
                else:
                    new.append((u, y))
            new.append(pts[-1])
            e, x = foot_to_edge(C, k, pts[0][0])
            if rng.random() < 0.7:
                out += side_trip(cmd(e), x)
            # a dip to the 1-skeleton just after entering and just before leaving is also eps-close
            if rng.random() < 0.4:
                u0 = pts[0][0]
                du = min(eps/4, 1-(u0-math.floor(u0)) if u0 != math.floor(u0) else eps/4)*0.5
                out.append(('cell', k, [(u0, 0.0), (u0+du/2, eps/8), (u0+du, 0.0)]))
                new = [(u0+du, 0.0)]+new[1:]
            out.append(('cell', k, new))
            e, x = foot_to_edge(C, k, pts[-1][0])
            if rng.random() < 0.7:
                out += side_trip(cmd(e), x)
    return out


# ---- examples with an independent class invariant -----------------------------------
def developing(C, place, per=None):
    """Class invariant from a map of K^1 into the plane (or a quotient): `place` sends an
    edge of K to (start, end) in R^2; cells are followed by their feet, the lift after a
    cell visit is obtained by going round the boundary in the plane (well defined as
    every cell boundary closes up in the plane)."""
    def inv(path):
        x = [0.0, 0.0]
        for pc in path:
            if pc[0] == 'along':
                (a, b), (c, d) = place[pc[1]]
                t = pc[3]-pc[2]
                x[0] += t*(c-a)
                x[1] += t*(d-b)
            else:
                k, pts = pc[1], pc[2]
                w = C.cells[k]
                m = len(w)

                def at(u):
                    u %= m
                    p = [0.0, 0.0]
                    for i in range(m):
                        e, sg = w[i]
                        (a, b), (c, d) = place[e]
                        t = min(max(u-i, 0), 1)*sg
                        p[0] += t*(c-a)
                        p[1] += t*(d-b)
                    return p
                p, q = at(pts[0][0]), at(pts[-1][0])
                x[0] += q[0]-p[0]
                x[1] += q[1]-p[1]
        return x
    return inv


def word_path(C, v, W):
    out = []
    for c, sg in W:
        e = (C.out[v] if sg > 0 else C.inn[v])[c]
        out.append(('along', e, 0.0, 1.0) if sg > 0 else ('along', e, 1.0, 0.0))
        v = C.edges[e][1] if sg > 0 else C.edges[e][0]
    return out


def examples():
    X = {}
    sq = {'x': (0, 1, 'a'), 'y': (1, 3, 'b'), 'u': (0, 2, 'b'), 'v': (2, 3, 'a')}
    X['square ab=ba'] = (Complex(4, sq, [[('x', 1), ('y', 1), ('v', -1), ('u', -1)]]), None)
    cyc = {'x': (0, 1, 'a'), 'y': (1, 2, 'a'), 'z': (2, 0, 'a')}
    X['triangle aaa'] = (Complex(3, cyc, [[('x', 1), ('y', 1), ('z', 1)]]), None)
    X['three discs on aaa'] = (Complex(3, cyc, [[('x', 1), ('y', 1), ('z', 1)], [('y', 1), ('z', 1), ('x', 1)],
                                                [('z', 1), ('x', 1), ('y', 1)]]), None)
    tri2 = {'x': (0, 1, 'a'), 'y': (1, 2, 'b'), 'z': (0, 2, 'c'), 'p': (2, 3, 'a'), 'q': (0, 3, 'b')}
    X['two triangles'] = (Complex(4, tri2, [[('x', 1), ('y', 1), ('z', -1)], [('z', 1), ('p', 1), ('q', -1)]]), None)
    X['disc on a a^-1'] = (Complex(2, {'x': (0, 1, 'a')}, [[('x', 1), ('x', -1)]]), None)
    # torus: one state
    T = Complex(1, {'x': (0, 0, 'a'), 'y': (0, 0, 'b')}, [[('x', 1), ('y', 1), ('x', -1), ('y', -1)]])
    X['torus'] = (T, developing(T, {'x': ((0, 0), (1, 0)), 'y': ((0, 0), (0, 1))}))
    # annulus: a turns mod 4, b goes up one level
    E, cells = {}, []
    for i in range(4):
        for l in (0, 1):
            E[f'a{i}{l}'] = (2*i+l, 2*((i+1) % 4)+l, 'a')
        E[f'b{i}'] = (2*i, 2*i+1, 'b')
    for i in range(4):
        cells.append([(f'a{i}0', 1), (f'b{(i+1)%4}', 1), (f'a{i}1', -1), (f'b{i}', -1)])
    A = Complex(8, E, cells)
    pl = {e: (((0, 0), (1, 0)) if e[0] == 'a' else ((0, 0), (0, 1))) for e in E}
    X['annulus'] = (A, developing(A, pl))
    # projective plane: lift to the circle of length two double covering the loop
    R = Complex(1, {'x': (0, 0, 'a')}, [[('x', 1), ('x', 1)]])
    f = developing(R, {'x': ((0, 0), (1, 0))})

    def parity(path):
        # boundary length 2 is trivial in the group, so only the value mod 2 is an invariant
        t = 0.0
        for pc in path:
            if pc[0] == 'along':
                t += pc[3]-pc[2]
            else:
                t += pc[2][-1][0]-pc[2][0][0]
        return [t % 2, 0.0]
    X['projective plane'] = (R, parity)
    # a filled commuting square joined by c to a staircase a, b, a^-1 on which b is not
    # available at the start: the 2-cell of Q is absent there (K simply connected)
    E = dict(sq)
    E.update({'c': (0, 4, 'c'), 'p': (4, 5, 'a'), 'q': (5, 6, 'b'), 'r': (7, 6, 'a')})
    X['square + staircase'] = (Complex(8, E, [[('x', 1), ('y', 1), ('v', -1), ('u', -1)]]), None)
    # the same with b at the start leading elsewhere, so a wrong word can be legal but end wrong
    E = dict(E)
    E['s'] = (4, 8, 'b')
    X['square + wrong turn'] = (Complex(9, E, [[('x', 1), ('y', 1), ('v', -1), ('u', -1)]]), None)
    # 3x3 grid of states, one of the four squares missing: winding round the hole
    n = 3
    V = {(i, j): i*n+j for i in range(n) for j in range(n)}
    E, cells = {}, []
    for i in range(n):
        for j in range(n):
            if i+1 < n:
                E[f'a{i}{j}'] = (V[i, j], V[i+1, j], 'a')
            if j+1 < n:
                E[f'b{i}{j}'] = (V[i, j], V[i, j+1], 'b')
    for i in range(n-1):
        for j in range(n-1):
            if (i, j) != (1, 1):
                cells.append([(f'a{i}{j}', 1), (f'b{i+1}{j}', 1), (f'a{i}{j+1}', -1), (f'b{i}{j}', -1)])
    Gd = Complex(n*n, E, cells)

    def winding(path):
        """signed crossings of a ray from the hole (1.5,1.5) in direction +x, i.e. of the
        edge b21, computed from kK through any crossing walk of the 1-skeleton"""
        t = 0.0
        for pc in path:
            if pc[0] == 'along':
                if pc[1] == 'b21':
                    t += pc[3]-pc[2]
            else:
                # edge b21 borders no cell, so cell visits never cross it
                pass
        return [t, 0.0]
    assert not any(e == 'b21' for w in cells for e, _ in w)
    X['grid with a hole'] = (Gd, winding)
    return X


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    for name, (C, inv) in examples().items():
        rng = random.Random(12345)
        slackQ = slackK = 1e9
        bad = {'illegal': 0, 'wrong end': 0, 'class': 0, 'price': 0}
        longest = 0
        caps = 0
        for it in range(N):
            v, w, kK = random_play(C, rng, rng.randrange(1, 14))
            kQ = perturb(C, kK, rng, EPS)
            # decoder on the controller path; its labels are commands
            # (the perturbed path already stores commands for 'along' pieces)
            bQ = decode(C, kQ, lambda e: C.edges[e][2] if e in C.edges else e)
            W = reduce_moves(bQ)
            end = C.word_from(v, W)
            if MODE:
                bad['illegal'] += end is None
                bad['wrong end'] += end is not None and end != w
                bad['price'] += len(W) > length(C, kQ)+1e-9
                if end == w and inv:
                    a, b = inv(kK), inv(word_path(C, v, W))
                    d = [p-q for p, q in zip(a, b)]
                    if name == 'projective plane':
                        d = [(x+1) % 2-1 for x in d]
                    bad['class'] += max(map(abs, d)) > 1e-6
                continue
            assert end == w, (name, it, 'illegal or wrong end', v, w, W)
            # Theorem 1: decoder in K itself
            bK = decode(C, kK, lambda e: e)
            WK = reduce_moves(bK)
            WKc = [(C.edges[e][2], s) for e, s in WK]
            assert C.word_from(v, WKc) == w
            LQ, LK = length(C, kQ), length(C, kK)
            assert len(W) <= LQ+1e-9 and len(WK) <= LK+1e-9
            slackQ, slackK = min(slackQ, LQ-len(W) if W else 1e9), min(slackK, LK-len(WK) if WK else 1e9)
            longest = max(longest, len(W))
            caps += sum(pc[0] == 'cell' and max(y for _, y in pc[2]) >= len(C.cells[pc[1]])/4 for pc in kQ)
            if inv:
                a, b, c = inv(kK), inv(word_path(C, v, W)), inv(word_path(C, v, WKc))
                mod = 2 if name == 'projective plane' else None
                for z in (b, c):
                    for p, q in zip(a, z):
                        d = p-q
                        if mod:
                            d = (d+1) % 2-1
                        assert abs(d) < 1e-6, (name, it, 'class', a, z)
        if MODE:
            print(f"WEAKENED {MODE} {name:20s} plays {N} failures {bad}", flush=True)
            continue
        print(f"{name:20s} plays {N} cap visits {caps} longest word {longest} "
              f"min(length-|W|) over nonempty W: controller {slackQ:.4f}, K {slackK:.4f}; "
              f"all words legal, right end{', right class' if inv else ' (K simply connected)'}", flush=True)


if __name__ == '__main__':
    if len(sys.argv) > 2:
        MODE = sys.argv[2]
    main()
