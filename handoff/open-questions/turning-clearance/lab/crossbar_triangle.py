"""Three families of plates, each crossing the other two, as exact integer boxes.

Family 0 slides along x, family 1 along y, family 2 along z. Every plate of family F crosses every
plate of family F+1 (mod 3) in one field of studs, and each field carries any table of forbidden
pairs of stops. See research/universal/crossbar_triangle.md for the plan and the proof.

A solid is a list of boxes (low corner, high corner), corners included and excluded. All tests
compare boxes, so nothing is rounded.

python -B lab/crossbar_triangle.py                   random tables, all tests
python -B lab/crossbar_triangle.py --snug            the 21-click Snug example
python -B lab/crossbar_triangle.py --boxes 3 1       boxes for 3 stops, 1 plate in each family
"""
import argparse
import json
import random
from fractions import Fraction
from itertools import combinations, product


# ---- boxes ----

def meets(a, b):
    return all(a[0][k] < b[1][k] and b[0][k] < a[1][k] for k in range(3))


def collide(p, q):
    return any(meets(a, b) for a in p for b in q)


def moved(boxes, v):
    return [(tuple(l[k] + v[k] for k in range(3)), tuple(h[k] + v[k] for k in range(3)))
            for l, h in boxes]


def swept(boxes, v):
    """Every place passed while the boxes slide by v, which must lie along one axis."""
    assert sum(x != 0 for x in v) <= 1
    return [(tuple(l[k] + min(v[k], 0) for k in range(3)),
             tuple(h[k] + max(v[k], 0) for k in range(3))) for l, h in boxes]


def minus(boxes, hole):
    """The boxes with one box cut out."""
    out = []
    for l, h in boxes:
        if not meets((l, h), hole):
            out.append((l, h))
            continue
        l, h = list(l), list(h)
        for k in range(3):
            if l[k] < hole[0][k]:
                out.append((tuple(l), tuple(h[:k] + [hole[0][k]] + h[k+1:])))
                l[k] = hole[0][k]
            if hole[1][k] < h[k]:
                out.append((tuple(l[:k] + [hole[1][k]] + l[k+1:]), tuple(h)))
                h[k] = hole[1][k]
    return out


def share_face(a, b):
    touch = 0
    for k in range(3):
        low, high = max(a[0][k], b[0][k]), min(a[1][k], b[1][k])
        if low > high:
            return False
        touch += low == high
    return touch <= 1


def connected(boxes):
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for j in range(len(boxes)):
            if j not in seen and share_face(boxes[i], boxes[j]):
                seen.add(j)
                todo.append(j)
    return len(seen) == len(boxes)


# ---- the design ----

class Triangle:
    """n stops, m plates in each family, walls g thick. bad[F,i,j] is a set of pairs (a,b): plate i
    of family F at stop a forbids plate j of family F+1 at stop b."""

    def __init__(self, n, m=1, g=1, bad=None):
        self.n, self.m, self.g, self.bad = n, m, g, bad or {}
        self.W = n + 3                      # from plate to plate
        self.e = n + 4                      # first field
        self.X = self.e + m*self.W          # inner face of the walls
        self.T = self.X + g                 # outer face
        self.D = 2 + m*self.W               # how far the parts reach to the other side

    def world(self, F, boxes):
        """Local axes: u the way the plate slides, v toward its own studs' partner fingers, w up."""
        def turn(p):
            q = [0, 0, 0]
            q[F], q[(F+1) % 3], q[(F+2) % 3] = p
            return tuple(q)
        return [(turn(l), turn(h)) for l, h in boxes]

    def closed(self, F, i, j, s, t):
        return not (0 <= s < self.n and 0 <= t < self.n) or (s, t) in self.bad.get((F, i, j), ())

    def shelf(self, i):
        I = i*self.W
        return ((-self.D, 3, -2-I), (self.T, self.e+I+self.n+1, -I))

    def rod(self, F, i, k):
        I, u = i*self.W, self.e + k*self.W
        return self.world(F, [((u, 1, -2-I), (u+1, self.e+I+self.n+1, -1-I))])

    def body(self, F, i):
        """A plate without its fingers. The fingers leave grooves."""
        I, e, W = i*self.W, self.e, self.W
        out = [self.shelf(i)]
        for k in range(self.m):
            out = minus(out, ((e+k*W, 3, -2-I), (e+k*W+1, e+I+self.n+1, -1-I)))
        out.append(((-self.D, e-1+I, -2-I), (1, e+I+self.n+1, 0)))
        for j in range(self.m):
            for s, t in product(range(-1, self.n+1), repeat=2):
                if self.closed(F, i, j, s, t):
                    u, v = -2-j*W-s, e+I+t
                    out.append(((u, v, 0), (u+1, v+1, 2)))
        return self.world(F, out)

    def plate(self, F, i):
        return self.body(F, i) + [b for k in range(self.m) for b in self.rod(F, i, k)]

    def wall(self, F):
        out = [((self.X, 2, -self.D), (self.T, self.T, self.T))]
        for i in range(self.m):
            I = i*self.W
            out = minus(out, ((self.X, 3, -2-I), (self.T, self.e+I+self.n+1, -I)))
        return self.world(F, out)

    def frame(self):
        return [b for F in range(3) for b in self.wall(F)]

    def names(self):
        return [(F, i) for F in range(3) for i in range(self.m)]

    def good(self, stop):
        return all((stop[F, i], stop[(F+1) % 3, j]) not in self.bad.get((F, i, j), ())
                   for F in range(3) for i in range(self.m) for j in range(self.m))

    def along(self, F, d):
        return tuple(d if k == F else 0 for k in range(3))

    def size(self):
        """Edge of the cube around all positions."""
        return self.D + self.T + self.n - 1


def fits(t, parts, stop):
    """True when no two parts share a cube. Pairs are tested, the frame included."""
    here = {p: moved(b, t.along(p[0], stop[p])) for p, b in parts.items()}
    solids = list(here.values()) + [t.frame()]
    return not any(collide(p, q) for p, q in combinations(solids, 2))


def positions(t, limit, rng):
    names = t.names()
    if t.n**len(names) <= limit:
        for a in product(range(t.n), repeat=len(names)):
            yield dict(zip(names, a))
    else:
        for _ in range(limit):
            yield {p: rng.randrange(t.n) for p in names}


def check(t, limit=300, rng=None):
    """All claims of the note for one machine. Returns (positions tested, legal ones)."""
    rng = rng or random.Random(1)
    parts = {p: t.plate(*p) for p in t.names()}
    bodies = {p: t.body(*p) for p in t.names()}
    frame = t.frame()
    assert connected(frame)
    assert all(connected(b) for b in parts.values()) and all(connected(b) for b in bodies.values())
    far = 3*t.size()
    tested = legal = 0
    for stop in positions(t, limit, rng):
        tested += 1
        ok = fits(t, parts, stop)
        assert ok == t.good(stop), stop
        if not ok:
            continue
        legal += 1
        if legal > 12:
            continue
        for (F, i), b in parts.items():
            b = moved(b, t.along(F, stop[F, i]))
            # the slit holds the plate
            for k in (1, 2):
                for d in (-1, 1):
                    assert collide(moved(b, t.along((F+k) % 3, d)), frame)
        # bodies come in lengthwise, each alone, whatever the others do
        home = {p: moved(b, t.along(p[0], stop[p])) for p, b in bodies.items()}
        for p in home:
            path = swept(home[p], t.along(p[0], -far))
            assert not collide(path, frame)
            for q in home:
                if q != p:
                    assert not collide(path, swept(home[q], t.along(q[0], -far)))
        # then the fingers, each alone
        rods = {(F, i, k): moved(t.rod(F, i, k), t.along(F, stop[F, i]))
                for F, i in t.names() for k in range(t.m)}
        for r, b in rods.items():
            path = swept(b, t.along((r[0]+1) % 3, far))
            assert not collide(path, frame)
            assert not any(collide(path, h) for h in home.values())
            assert not any(collide(path, swept(c, t.along((s[0]+1) % 3, far)))
                           for s, c in rods.items() if s != r)
    return tested, legal


# ---- plates in one piece with shallow studs ----

def slim(t, alpha, depth):
    """One plate in each family. Studs and fingers have side alpha and overlap by depth in height."""
    c = (1 - Fraction(alpha))/2
    out = []
    for F in range(3):
        W, e, n = t.W, t.e, t.n
        boxes = [t.shelf(0), ((-t.D, e-1, -2), (1, e+n+1, 0))]
        for s, v in product(range(-1, n+1), repeat=2):
            if t.closed(F, 0, 0, s, v):
                boxes.append(((-2-s+c, e+v+c, 0), (-1-s-c, e+v+1-c, 2)))
        boxes.append(((e+c, 2-Fraction(depth), -2+c), (e+1-c, 3, -1-c)))
        out.append(t.world(F, boxes))
    return out


def split_frame(t):
    """The frame cut by three planes: the corner block and one slit block for each plate."""
    corner, blocks = [], []
    for F in range(3):
        low = ((t.X, 2, -t.D), (t.T, t.T, 2))
        blocks.append(t.world(F, minus([low], ((t.X, 3, -2), (t.T, t.e+t.n+1, 0)))))
        corner += t.world(F, [((t.X, 2, 2), (t.T, t.T, t.T))])
    return corner, blocks


def apart_in_one_piece(t, alpha, depth, stop):
    """Take three one-piece plates off, each with its slit block, by straight slides of one plate
    at a time. Works when depth <= 2(1-alpha). Returns False when a slide hits something."""
    plates, (corner, blocks) = slim(t, alpha, depth), split_frame(t)
    still = {F: moved(plates[F], t.along(F, stop[F, 0])) + blocks[F] for F in range(3)}
    still[3] = corner
    far, depth = 3*t.size(), Fraction(depth)
    plan = [(1, 2, depth/2), (0, 2, -depth/2), (0, 1, 3), (0, 2, -far), (1, 0, -far), (2, 1, -far)]
    for who, axis, d in plan:
        path = swept(still[who], t.along(axis, d))
        if any(collide(path, b) for p, b in still.items() if p != who):
            return False
        still[who] = moved(still[who], t.along(axis, d))
    return True


def free_plates_part(t, alpha, depth, stop, steps=4):
    """Breadth first search over translations of plates 0 and 1 against plate 2, without a frame.
    The grid is (1-alpha)/steps. True when some pair of plates is lifted clear of its studs."""
    g = 1 - Fraction(alpha)
    unit = g/steps
    plates = slim(t, alpha, depth)
    plates = [moved(plates[F], t.along(F, stop[F, 0])) for F in range(3)]
    start = (0,)*6
    seen, todo = {start}, [start]
    while todo:
        new = []
        for p in todo:
            for k in range(6):
                for d in (-1, 1):
                    q = p[:k] + (p[k]+d,) + p[k+1:]
                    if q in seen:
                        continue
                    a = [tuple(unit*x for x in q[:3]), tuple(unit*x for x in q[3:]), (0, 0, 0)]
                    here = [moved(plates[F], a[F]) for F in range(3)]
                    if any(collide(here[F], here[(F+1) % 3]) for F in range(3)):
                        continue
                    lift = [a[(F+1) % 3][(F+2) % 3] - a[F][(F+2) % 3] for F in range(3)]
                    if max(lift) >= depth:
                        return True
                    seen.add(q)
                    new.append(q)
        todo = new
    return False


# ---- loose plates in their slits ----

def trimmed(t, r):
    """One plate in each family and the frame, every outer face moved in by r/2. Two or four studs
    side by side stay joined. Edges of the frame that nothing comes near are left as they are."""
    c, n, e = Fraction(r)/2, t.n, t.e
    plates, frame = [], []
    for F in range(3):
        boxes = [((-t.D+c, 3+c, -2+c), (t.T-c, e+n+1-c, -c)), ((e+c, 1+c, -2+c), (e+1-c, 4, -1-c))]
        for s, v in product(range(-1, n+1), repeat=2):
            for a, b in product((1, 2), repeat=2):
                if s+a <= n+1 and v+b <= n+1 and all(t.closed(F, 0, 0, s+x, v+y)
                                                     for x in range(a) for y in range(b)):
                    boxes.append(((-1-s-a+c, e+v+c, -1), (-1-s-c, e+v+b-c, 2-c)))
        plates.append(t.world(F, boxes))
        frame += t.world(F, minus([((t.X+c, 2+c, -t.D), (t.T-c, t.T, t.T))],
                                  ((t.X, 3-c, -2-c), (t.T, e+n+1+c, c))))
    return plates, frame


def meets_moving(a, b, v):
    """Box a slides by the vector v while b stands still. Do the insides ever overlap?"""
    low, high = Fraction(0), Fraction(1)
    for k in range(3):
        if v[k] == 0:
            if not (a[0][k] < b[1][k] and b[0][k] < a[1][k]):
                return False
        else:
            x = sorted((Fraction(b[0][k]-a[1][k])/v[k], Fraction(b[1][k]-a[0][k])/v[k]))
            low, high = max(low, x[0]), min(high, x[1])
    return low < high


def follow(parts, route):
    """All parts go together from one list of places to the next, in straight lines."""
    for now, then in zip(route, route[1:]):
        go = [tuple(Fraction(b)-a for a, b in zip(p, q)) for p, q in zip(now, then)]
        for i, j in combinations(range(len(parts)), 2):
            v = tuple(go[i][k] - go[j][k] for k in range(3))
            if any(meets_moving(a, b, v) for a in moved(parts[i], now[i])
                   for b in moved(parts[j], now[j])):
                return False
    return True


def split_reading(r):
    """Two stops, and every plate may be out only when the next one is out. Nothing can move in
    whole steps. The plates cheat by leaning r to the side in their slits: plate 0 stands half way,
    and its two partners read it as in and as out. True when the whole route is free."""
    t = Triangle(2, 1, 1, {(F, 0, 0): {(1, 0)} for F in range(3)})
    plates, frame = trimmed(t, r)
    h = Fraction(1, 2)
    # places of plate 0 (slides x), plate 1 (slides y, leans x), plate 2 (slides z, leans x)
    route = [[(0, 0, 0), (0, 0, 0), (0, 0, 0)],
             [(h, 0, 0), (r, 0, 0), (-r, 0, 0)],
             [(h, 0, 0), (r, 0, 0), (-r, 0, 1)],
             [(h, 0, 0), (r, 1, 0), (-r, 0, 1)],
             [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    return follow(plates + [frame], [places + [(0, 0, 0)] for places in route])


# ---- Snug ----

SNUG = """@-o-o-o   @ o-o-o   @-o-o o
      |   | | | |     |
o-o-o-o   o o o-o   o-o o o
|         | | | |   | | | |
o-o o o   o o o o   o-o-o-o
| | | |   | |   |     |   |
o o-o-o   o-o o-o   o o o-o"""
SNUG_ROUTE = ("333 233 232 231 131 121 021 020 010 011 111 211 212 213 313 303 203 202 201 101 "
              "001 000")


def snug_tables():
    """A maze with lanes becomes a table with 2k-1 stops: a lane is a stop between two places."""
    lines = [line.ljust(27) for line in SNUG.splitlines()]
    bad = {}
    for F in range(3):
        bad[F, 0, 0] = {(a, b) for a in range(7) for b in range(7)
                        if lines[b][10*F + a] not in "@o-|"}
    return bad


def solve(t, start, goal):
    names = t.names()
    first = dict(zip(names, start))
    assert t.good(first)
    dist, todo = {tuple(start): 0}, [tuple(start)]
    while todo:
        new = []
        for p in todo:
            for k in range(len(p)):
                for d in (-1, 1):
                    q = p[:k] + (p[k]+d,) + p[k+1:]
                    if 0 <= q[k] < t.n and q not in dist and t.good(dict(zip(names, q))):
                        dist[q] = dist[p] + 1
                        new.append(q)
        todo = new
    return dist.get(tuple(goal))


def random_tables(n, m, density, rng):
    return {(F, i, j): {ab for ab in product(range(n), repeat=2) if rng.random() < density}
            for F in range(3) for i in range(m) for j in range(m)}


def main():
    ask = argparse.ArgumentParser(description=__doc__,
                                  formatter_class=argparse.RawDescriptionHelpFormatter)
    ask.add_argument("--snug", action="store_true")
    ask.add_argument("--boxes", nargs=2, type=int, metavar=("STOPS", "PLATES"))
    ask.add_argument("--seed", type=int, default=1)
    a = ask.parse_args()
    rng = random.Random(a.seed)
    if a.boxes:
        t = Triangle(*a.boxes)
        out = {f"plate {F} {i}": t.plate(F, i) for F, i in t.names()}
        print(json.dumps({"frame": t.frame(), **out}))
    elif a.snug:
        t = Triangle(7, 1, 2, snug_tables())
        print("positions, legal:", check(t, limit=343))
        print("clicks:", solve(t, (6, 6, 6), (0, 0, 0))/2, "edge of the cube:", t.size())
    else:
        for n, m in [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 2), (3, 2), (2, 3)]:
            for density in (0, .2, .4, .7):
                t = Triangle(n, m, 1 + rng.randrange(2), random_tables(n, m, density, rng))
                print(n, "stops", m, "plates, density", density, "tested, legal:",
                      check(t, 150, rng), "edge", t.size())


if __name__ == "__main__":
    main()
