"""What goes wrong in the closed triangle of three plates, and what it costs.

See research/universal/crossbar_triangle_limits.md. Plates 0, 1, 2 slide along x, y, z. Plate F carries
the studs for its pair with plate F+1 (mod 3), and plate F+1 feels them with one finger that points
along the axis F+2. ok[F][a][b] is True when plate F at stop a allows plate F+1 at stop b.

python -B lab/crossbar_triangle_limits.py            all tables of the note
"""
import math
import random
from collections import deque
from fractions import Fraction as Q
from itertools import combinations, product

R3 = range(3)


# ---- three plates with nothing around them: every plate has two readings ----
# A state is (a0,b0,a1,b1,a2,b2). a_F is the stop of plate F as its own studs read it, b_F the stop
# as its own finger reads it. a_F-b_F is the height to which plates F+1 and F+2 are off each other.

def maze_ok(ok, n, s):
    return all(0 <= s[2*F] < n and 0 <= s[2*((F+1) % 3)+1] < n and ok[F][s[2*F]][s[2*((F+1) % 3)+1]]
               for F in R3)


def steps(s, tight=False):
    """One plate moves by one stop along one axis."""
    for F in R3:
        for d in (1, -1):
            for x, y in ((1, 1),) if tight else ((1, 1), (1, 0), (0, 1)):
                t = list(s)
                t[2*F] += d*x
                t[2*F+1] += d*y
                yield tuple(t)


def explore(ok, n, start, depth=None, tight=False):
    """Breadth first search. Returns distances, the greatest lift and the number of steps after which
    some lift first reaches the depth (None: never)."""
    dist, todo, free, top = {start: 0}, deque([start]), None, 0
    while todo:
        s = todo.popleft()
        for t in steps(s, tight):
            lift = [t[2*F]-t[2*F+1] for F in R3]
            if t in dist or min(lift) < 0 or not maze_ok(ok, n, t):
                continue
            top = max(top, *lift)
            if depth is not None and max(lift) >= depth:
                free = dist[s]+1 if free is None else free
                continue
            dist[t] = dist[s]+1
            todo.append(t)
    return dist, top, free


def slack(ok, n, stops):
    """The number of the note: how many whole stops the two readings of a plate can differ."""
    return explore(ok, n, tuple(x for a in stops for x in (a, a)))[1]


# ---- the same as solids ----

def meets(p, q):
    return all(p[0][k] < q[1][k] and q[0][k] < p[1][k] for k in R3)


def collide(A, B):
    return any(meets(p, q) for p in A for q in B)


def move(A, v):
    return [(tuple(l[k]+v[k] for k in R3), tuple(h[k]+v[k] for k in R3)) for l, h in A]


def sweep(A, axis, d):
    v = [d if k == axis else 0 for k in R3]
    return [(tuple(l[k]+min(v[k], 0) for k in R3), tuple(h[k]+max(v[k], 0) for k in R3)) for l, h in A]


def world(F, boxes):
    def turn(p):
        q = [0]*3
        for k in R3:
            q[(F+k) % 3] = p[k]
        return tuple(q)
    return [(turn(l), turn(h)) for l, h in boxes]


def trio(ok, n, alpha, h):
    """Three plates in one piece. Studs and fingers have side alpha and overlap by h. The tip of a finger
    touches the floor between the studs."""
    r, K, V = Q(alpha)/2, n+3, h+2
    E = V+n+3
    out = []
    for F in R3:
        b = [((-K-n-1, V, -K-1), (E+1, E+n+1, -K+1)), ((-K-n-1, E-2, -K-1), (-K+2, E+n+1, 0)),
             ((E-r, 0, -K-r), (E+r, V+1, -K+r))]
        for s, t in product(range(-1, n+1), repeat=2):
            if not (0 <= s < n and 0 <= t < n and ok[F][s][t]):
                b.append(((-K-s-r, E+t-r, 0), (-K-s+r, E+t+r, h)))
        out.append(world(F, b))
    return out


def readings(t):
    """From shifts t[F] of the plates to the six readings."""
    return tuple(t[F][F]-t[(F+j) % 3][F] for F in R3 for j in (1, 2))


def free_by_readings(ok, n, alpha, h, s):
    """The same question as 'no two of the three solids meet', from the readings alone."""
    for F in R3:
        lift = s[2*((F+2) % 3)]-s[2*((F+2) % 3)+1]
        if lift < 0:
            return False
        if lift >= h:
            continue
        a, b = s[2*F], s[2*((F+1) % 3)+1]
        for i, j in product(range(-1, n+1), repeat=2):
            if abs(a-i) < alpha and abs(b-j) < alpha and not (0 <= i < n and 0 <= j < n and ok[F][i][j]):
                return False
    return True


def finish(plates, t, F, far):
    """Plates F+1 and F+2 are off each other. Two straight slides take everything apart."""
    here = [move(plates[G], t[G]) for G in R3]
    Y, Z = (F+1) % 3, (F+2) % 3
    a = sweep(here[Z], Y, -far)
    b = sweep(here[Y], Z, far)
    return not (collide(a, here[F]) or collide(a, here[Y]) or collide(b, here[F]))


# ---- Snug as it is drawn: a core, three keys, three pins with heads, slots in a floor ----

SNUG = """@-o-o-o   @ o-o-o   @-o-o o
      |   | | | |     |
o-o-o-o   o o o-o   o-o o o
|         | | | |   | | | |
o-o o o   o o o o   o-o-o-o
| | | |   | |   |     |   |
o o-o-o   o-o o-o   o o o-o"""


def read_mazes(text):
    """Three mazes side by side become tables with 2n-1 stops. Odd stops are lanes."""
    lines = text.splitlines()
    n = len(lines)
    lines = [line.ljust(3*n+6) for line in lines]
    return n, [[[lines[b][(n+3)*F+a] in "@o-|" for b in range(n)] for a in range(n)] for F in R3]


def draw(ok, n):
    def sign(F, a, b):
        if a % 2 == b % 2 == 0:
            return "@" if a == b == 0 else "o"
        return "-|"[b % 2] if ok[F][a][b] else " "
    return "\n".join("   ".join("".join(sign(F, a, b) for a in range(n)) for F in R3).rstrip()
                     for b in range(n))


def loops(table):
    """Lanes that close a loop, for one maze. Each one cuts a loose island out of a slotted floor."""
    n = len(table)
    root = {(a, b): (a, b) for a in range(0, n, 2) for b in range(0, n, 2)}

    def find(v):
        while root[v] != v:
            v = root[v]
        return v
    out = []
    for a, b in product(range(n), repeat=2):
        if (a+b) % 2 and table[a][b]:
            u, v = ((a-1, b), (a+1, b)) if a % 2 else ((a, b-1), (a, b+1))
            if find(u) == find(v):
                out.append((a, b))
            root[find(u)] = find(v)
    return out


def without_loops(ok, n, start, goal):
    """Close one lane for each loop. Returns all ways that keep the length of the shortest play."""
    want = explore(ok, n, start, tight=True)[0].get(goal)
    out = []

    def go(now, closed):
        for F in R3:
            if loops(now[F]):
                for a, b in product(range(n), repeat=2):
                    if (a+b) % 2 and now[F][a][b]:
                        new = [[list(r) for r in t] for t in now]
                        new[F][a][b] = False
                        if len(loops(new[F])) < len(loops(now[F])):
                            go(new, closed+[(F, a, b)])
                return
        if explore(now, n, start, tight=True)[0].get(goal) == want:
            out.append((closed, now))
    go(ok, [])
    return out


def minus(boxes, hole):
    out = []
    for l, h in boxes:
        if not meets((l, h), hole):
            out.append((l, h))
            continue
        l, h = list(l), list(h)
        for k in R3:
            if l[k] < hole[0][k]:
                out.append((tuple(l), tuple(hole[0][k] if i == k else h[i] for i in R3)))
                l[k] = hole[0][k]
            if hole[1][k] < h[k]:
                out.append((tuple(hole[1][k] if i == k else l[i] for i in R3), tuple(h)))
                h[k] = hole[1][k]
    return out


def pieces(boxes):
    """Number of connected pieces, joined through faces."""
    def face(p, q):
        touch = 0
        for k in R3:
            lo, hi = max(p[0][k], q[0][k]), min(p[1][k], q[1][k])
            if lo > hi:
                return False
            touch += lo == hi
        return touch <= 1
    left, count = set(range(len(boxes))), 0
    while left:
        count += 1
        todo = [left.pop()]
        while todo:
            i = todo.pop()
            near = [j for j in left if face(boxes[i], boxes[j])]
            left.difference_update(near)
            todo += near
    return count


NECK, LANE = Q(4), Q(23, 5)


def literal(ok, n):
    """The layout of snug_fit.py in mm with the slots added: core 60, plates 12, stops 7 apart, heads 9 wide.
    Pin F stands in the edge of plate F+1 and runs in the maze of plate F. Returns core, plates, keys, pins."""
    C, L = 60, 72
    core = [((0, 0, 0), (C, C, C))]
    plates, keys, pins = [], [], []
    for F in R3:
        b = [((0, 0, C), (L, C, L))] + ([((C, C, C), (L, L, L))] if F == 0 else [])
        b = minus(b, ((39, 22, C+3), (70, 53, L)))
        b = minus(b, ((4, 4, C+3), (57, 16, L)))
        b = minus(b, ((6, 6, C), (56, 14, C+3)))
        w = LANE/2
        for s, t in product(range(n), repeat=2):
            if ok[F][s][t]:
                # plate F out by 7s/2 brings the place s of its maze to the pin
                u, v = 65-Q(7*s, 2), 27+Q(7*t, 2)
                p, q = Q(7, 2)*(s % 2), Q(7, 2)*(t % 2)
                b = minus(b, ((u-p-w, v-q-w, C), (u+p+w, v+q+w, C+3)))
        plates.append(world(F, b))
        keys.append(world(F, [((28, 7, C), (55, 13, C+3)), ((27, 5, C+3), (56, 15, C+Q(11, 2)))]))
        r, k = NECK/2, Q(9, 2)
        pins.append(world(F, [((65-r, 27-r, C), (65+r, 27+r, C+3)),
                              ((65-k, 27-k, C+3), (65+k, 27+k, C+Q(11, 2)))]))
    return core, plates, keys, pins


def literal_check(ok, n):
    """Fit at all positions, free pushes, blocked closed places, assembly. Returns a small report."""
    core, plates, keys, pins = literal(ok, n)
    legal = blocked = 0
    for stop in product(range(n), repeat=3):
        out = [[Q(7*stop[F], 2) if k == F else 0 for k in R3] for F in R3]
        P = [move(plates[F], out[F]) for F in R3]
        N = [move(pins[F], out[(F+1) % 3]) for F in R3]
        for A, B in combinations([core]+P+keys, 2):
            assert not collide(A, B)
        good = [ok[F][stop[F]][stop[(F+1) % 3]] for F in R3]
        for F in R3:
            assert collide(N[F], P[F]) == (not good[F]), (stop, F)
            for A in [core, P[(F+2) % 3], *keys]:
                assert not collide(N[F], A)
        assert not any(collide(p, q) for p, q in combinations(N, 2))
        legal += all(good)
        blocked += not all(good)
        if all(good):
            # plates come straight onto the core, in any order, then keys and pins from outside
            lines = [sweep(P[F], (F+2) % 3, 500) for F in R3]
            assert not any(collide(a, core) for a in lines)
            assert not any(collide(a, b) for a, b in combinations(lines, 2))
            for group in (keys, N):
                for F in R3:
                    way = sweep(group[F], (F+2) % 3, 500)
                    assert not any(collide(way, A) for A in [core]+P)
                    assert not any(collide(way, A) for A in keys+N if A is not group[F])
    return legal, blocked, [pieces(p) for p in plates]
