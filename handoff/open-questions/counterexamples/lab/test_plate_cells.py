"""Exact search of all plays of small shared plates.

Claims: research/universal/lane_plate.md, exact_rods.md, free_plate.md and
Theorem 4 of hidden_parts.md. The tracks are drawn again here from the text.
Nothing is imported from the other scripts.

A pose is (x, y, p_1, z_1, ..., p_r, z_r). Every pose within delta of the
tracks is allowed, touching included, so the search gives the player the
largest freedom that the notes permit. The pose space is then a finite union
of convex cells, one per choice of a track segment for every display. Two
cells can be joined exactly when they meet, so connected parts of the cell
graph decide every continuous play. All arithmetic is rational.
"""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations, product
import random

DELTA = Q(1, 8)


def injections(n, size=None):
    """All partial injections, a tuple of targets with None for blocked."""
    for row in product([None]+list(range(1, n+1)), repeat=n):
        hit = [j for j in row if j]
        if len(hit) == len(set(hit)):
            yield row


def draw(rows, n, flat=False):
    """Track segments in (x, y-p, z). flat=True forgets the offsets p."""
    S, L, k = 12*(n+1), 12*n+4, len(rows)
    out = [((0, 0, 4*i), (0, (2*k-1)*S, 4*i)) for i in range(1, len(rows[0])+1)]
    for a, row in enumerate(rows):
        for i, j in enumerate(row, 1):
            if not j:
                continue
            y, u, v, o = 2*a*S, 4*i, 4*j, 0 if flat else 4*i
            pts = [(0, y, u), (2, y, u), (2+4*n, y-o, u), (2+8*n, y-o, v),
                   (L-2, y, v), (L, y, v), (L, y+S, v), (0, y+S, v)]
            out += list(zip(pts, pts[1:]))
    return out


def slab(seg, d):
    """Half spaces (ax, aq, az, c) of segment plus the closed cube of radius d."""
    a, b = seg
    e = [b[i]-a[i] for i in range(3)]
    normals = [(1, 0, 0), (0, 1, 0), (0, 0, 1),
               (0, e[2], -e[1]), (-e[2], 0, e[0]), (e[1], -e[0], 0)]
    out = []
    for w in normals:
        if not any(w):
            continue
        for s in (1, -1):
            v = tuple(s*t for t in w)
            top = max(sum(p*q for p, q in zip(v, pt)) for pt in seg)
            out.append(v+(top+d*sum(map(abs, v)),))
    return out


def project(half, P):
    """Eliminate z and then p. Half planes (ax, ay, c) in the plate position."""
    half = half+[(0, 0, 1, P), (0, 0, -1, 1)]
    flat = [h[:2]+h[3:] for h in half if h[2] == 0]
    for h in half:
        if h[2] > 0:
            for g in half:
                if g[2] < 0:
                    flat.append(tuple(-g[2]*h[i]+h[2]*g[i] for i in (0, 1, 3)))
    # Now A x + B q <= c, with q = y-p and -1 <= p <= P.
    up = [(a, b, c, 0) for a, b, c in flat if b > 0]+[(0, 1, 1, 1)]
    low = [(a, b, c, 0) for a, b, c in flat if b < 0]+[(0, -1, P, -1)]
    best = {}
    todo = [(a, 0, c) for a, b, c in flat if b == 0]
    for a, b, c, t in up:       # a x + b q <= c + t y
        for f, g, h, s in low:
            todo.append((-g*a+b*f, g*t-b*s, -g*c+b*h))
    for a, b, c in todo:
        m = max(abs(a), abs(b))
        if m == 0:
            if c < 0:
                return None
            continue
        key = Q(a)/m, Q(b)/m
        best[key] = min(best.get(key, Q(c)/m), Q(c)/m)
    return [(a, b, c) for (a, b), c in best.items()]


def clip(poly, planes):
    """Closed clipping of a convex polygon, which may shrink to a point."""
    for a, b, c in planes:
        if not poly:
            return []
        val = [a*x+b*y-c for x, y in poly]
        if max(val) <= 0:
            continue
        out = []
        for i, (pt, v) in enumerate(zip(poly, val)):
            if v <= 0:
                out.append(pt)
            j = (i+1) % len(poly)
            w = val[j]
            if v*w < 0:
                t = v/(v-w)
                out.append(tuple(s+t*(r-s) for s, r in zip(pt, poly[j])))
        poly = list(dict.fromkeys(out))
    return poly


class Plate:
    def __init__(self, tables, delta=DELTA, n=None, flat=False):
        self.tables = tables
        self.n = n or max(len(rows[0]) for rows in tables)
        self.k = len(tables[0])
        self.S, self.L = 12*(self.n+1), 12*self.n+4
        self.M, self.P = (2*self.k-1)*self.S, 4*self.n+1
        self.delta = delta
        self.segs = [draw(rows, self.n, flat) for rows in tables]
        self.memo = [{} for _ in tables]
        box = [(Q(-1), Q(-1)), (Q(self.L+1), Q(-1)),
               (Q(self.L+1), Q(self.M+1)), (Q(-1), Q(self.M+1))]
        self.box = box
        self.cells = {}
        for c in product(*(range(len(s)) for s in self.segs)):
            poly = self.meet([c])
            if poly:
                self.cells[c] = poly
        near = []
        for r, segs in enumerate(self.segs):
            near.append({s: [t for t in range(len(segs))
                             if self.planes(r, (s, t)) is not None]
                         for s in range(len(segs))})
        self.links = {}
        for c in self.cells:
            for d in product(*(near[r][s] for r, s in enumerate(c))):
                if c < d and d in self.cells:
                    poly = self.meet([c, d])
                    if poly:
                        self.links[c, d] = poly

    def planes(self, r, which):
        key = tuple(sorted(set(which)))
        if key not in self.memo[r]:
            half = [h for s in key for h in slab(self.segs[r][s], self.delta)]
            self.memo[r][key] = project(half, self.P)
        return self.memo[r][key]

    def meet(self, cells):
        poly = self.box
        for r in range(len(self.segs)):
            p = self.planes(r, [c[r] for c in cells])
            if p is None:
                return []
            poly = clip(poly, p)
            if not poly:
                return []
        return poly

    def parts(self, lo, hi):
        """Connected parts of the pose space over lo <= x <= hi."""
        strip = [(-1, 0, -lo), (1, 0, hi)]
        live = {c: clip(p, strip) for c, p in self.cells.items()}
        live = {c: p for c, p in live.items() if p}
        boss = {c: c for c in live}

        def find(c):
            while boss[c] != c:
                boss[c] = boss[boss[c]]
                c = boss[c]
            return c
        for (c, d), p in self.links.items():
            if c in live and d in live and clip(p, strip):
                boss[find(c)] = find(d)
        return {c: find(c) for c in live}, live

    def locate(self, x, y, pz):
        """A cell containing one given pose."""
        out = []
        for segs, (p, z) in zip(self.segs, pz):
            q = (x, y-p, z)
            out.append([s for s, g in enumerate(segs)
                        if all(a*q[0]+b*q[1]+e*q[2] <= c
                               for a, b, e, c in slab(g, self.delta))])
        return next(iter(product(*out)), None)


def rules(plate):
    """States and the edges (left tuple, command, lane, right tuple)."""
    states = list(product(*(range(1, len(t[0])+1) for t in plate.tables)))
    edges = []
    for a in range(plate.k):
        for s in states:
            out = tuple(t[a][i-1] for t, i in zip(plate.tables, s))
            if None not in out:
                edges += [(s, a, 0, out), (out, a, 1, out)]
    return states, edges


def distances(states, edges):
    """Shortest signed words by search of the rule table alone."""
    step = {s: set() for s in states}
    for s, a, lane, t in edges:
        if lane == 0:
            step[s].add(t)
            step[t].add(s)
    table = {}
    for s in states:
        seen = {s: 0}
        queue = deque([s])
        while queue:
            u = queue.popleft()
            for v in step[u]:
                if v not in seen:
                    seen[v] = seen[u]+1
                    queue.append(v)
        for t in states:
            table[s, t] = seen.get(t)
    return table


class Broken(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Broken(why)


def audit(plate):
    """Check lifting, decoding and the exact price for every play at once."""
    L, S = plate.L, plate.S
    states, edges = rules(plate)
    left, _ = plate.parts(Q(-1), Q(1))
    mid, mid_live = plate.parts(Q(1), Q(L-1))
    right, _ = plate.parts(Q(L-1), Q(L+1))
    still = lambda t: [(0, 4*i) for i in t]
    lname, rname = {}, {}
    for s in states:
        c = left.get(plate.locate(0, 0, still(s)))
        need(c is not None and c not in lname, 'two seats merge on the left')
        lname[c] = s
    need(set(left.values()) == set(lname), 'left pocket')
    for a, t in {(a, t) for _, a, _, t in edges}:
        c = right.get(plate.locate(L, (2*a+1)*S, still(t)))
        need(c is not None and c not in rname, 'two right seats merge')
        rname[c] = (a, t)
    need(set(right.values()) == set(rname), 'right pocket')
    ends = {}
    for c, m in mid.items():
        xs = [p[0] for p in mid_live[c]]
        ys = [p[1] for p in mid_live[c]]
        e = ends.setdefault(m, [set(), set(), ys[0], ys[0]])
        if min(xs) == 1:
            e[0].add(lname[left[c]])
        if max(xs) == L-1:
            e[1].add(rname[right[c]])
        e[2], e[3] = min([e[2]]+ys), max([e[3]]+ys)
    found = []
    for a, b, lo, hi in ends.values():
        need(len(a) == 1 and len(b) == 1, 'a strand has wrong ends')
        lane = round(Q(lo+hi, 2)/S)
        need(abs(lo-lane*S) <= 4*plate.n+1+plate.delta and
             abs(hi-lane*S) <= 4*plate.n+1+plate.delta, 'lane not readable')
        (s,), ((c, t),) = a, b
        need(c == lane//2, 'wrong command')
        found.append((s, c, lane % 2, t))
    need(sorted(found) == sorted(edges), 'strands differ from the rules')
    # Every crossing of the middle costs L-2 or more. Price by strokes.
    node = {}
    for s, c, lane, t in found:
        node.setdefault(('l', s), set()).add(('r', c, t))
        node.setdefault(('r', c, t), set()).add(('l', s))
    want = distances(states, edges)
    for s in states:
        seen = {('l', s): 0}
        queue = deque(seen)
        while queue:
            u = queue.popleft()
            for v in node.get(u, ()):
                if v not in seen:
                    seen[v] = seen[u]+1
                    queue.append(v)
        for t in states:
            d = seen.get(('l', t))
            need((None if d is None else d*(L-2)) ==
                 (None if want[s, t] is None else 2*(L-2)*want[s, t]), 'price')
    return lname, left


def rank(rows):
    """Rank over the field with two elements. Rows are integer bit sets."""
    piv = {}
    for r in rows:
        while r:
            b = r.bit_length()
            if b not in piv:
                piv[b] = r
                break
            r ^= piv[b]
    return len(piv)


def loops(plate):
    """Parts and independent loops of the whole pose space, by the nerve."""
    cells = {c: i for i, c in enumerate(plate.cells)}
    edge = {e: i for i, e in enumerate(plate.links)}
    nbr = {}
    for c, d in edge:
        nbr.setdefault(c, set()).add(d)
    tri = []
    for c, d in edge:
        for e in nbr[c] & nbr.get(d, set()):
            if plate.meet([c, d, e]):
                tri.append(1 << edge[c, d] | 1 << edge[c, e] | 1 << edge[d, e])
    one = rank([1 << cells[c] | 1 << cells[d] for c, d in edge])
    return len(cells)-one, len(edge)-one-rank(tri)


def expected_loops(plate):
    states, edges = rules(plate)
    names = [('l', s) for s in states]+list({('r', a, t) for _, a, _, t in edges})
    at = {v: i for i, v in enumerate(names)}
    r = rank([1 << at['l', s] | 1 << at['r', a, t] for s, a, _, t in edges])
    return len(names)-r, len(edges)-r


def decode(path, plate):
    """The note's decoder. It sees the plate polyline only."""
    L, S = plate.L, plate.S
    side, lane, strokes, cost = 0, None, [], Q(0)
    for (x, y), (u, v) in zip(path, path[1:]):
        f = lambda t: min(Q(L-1), max(Q(1), t))
        cost += abs(f(u)-f(x))
        half = Q(L, 2)
        if (x-half)*(u-half) <= 0 and x != u:
            lane = round((y+(v-y)*(half-x)/(u-x))/S)
        for t in (x, u):
            if (t >= L-1 and side == 0) or (t <= 1 and side == 1):
                side = 1-side
                strokes.append(lane)
    word = []
    for a, b in zip(strokes[::2], strokes[1::2]):
        if a//2 != b//2:
            raise Broken('lanes of two commands in one letter')
        if a != b:
            word.append((a//2, a % 2))
    return word, cost


def play(plate, left, rng, steps):
    """A random player with stops, turns and cut corners. Count the letters."""
    lname, part = left
    nbr = {}
    for (c, d), p in plate.links.items():
        nbr.setdefault(c, []).append((d, p))
        nbr.setdefault(d, []).append((c, p))

    def pick(poly):
        w = [rng.randrange(0, 5) for _ in poly]
        w[rng.randrange(len(w))] += 1
        return tuple(sum(a*p[i] for a, p in zip(w, poly))/sum(w) for i in (0, 1))
    cell = rng.choice([c for c in part if part[c] in lname])
    start = lname[part[cell]]
    path = [pick(clip(plate.cells[cell], [(1, 0, Q(1))]))]
    last, letters = None, 0
    for _ in range(steps):
        if cell in part and rng.random() < .3:
            path.append(pick(clip(plate.cells[cell], [(1, 0, Q(1))])))
            word, cost = decode(path, plate)
            state = start
            for a, back in word:
                hit = []
                for t, i in zip(plate.tables, state):
                    row = t[a]
                    hit.append((row.index(i)+1 if i in row else None) if back
                               else row[i-1])
                need(None not in hit, 'illegal word decoded')
                state = tuple(hit)
            need(state == lname[part[cell]], 'decoded to a wrong state')
            need(cost >= 2*(plate.L-2)*len(word), 'paid too little')
            letters += len(word)
            start, path = state, [path[-1]]
        opts = nbr.get(cell, [])
        if not opts:
            continue
        ahead = [o for o in opts if o[0] != last] or opts
        nxt, poly = rng.choice(ahead if rng.random() < .8 else opts)
        path.append(pick(poly))
        if rng.random() < .3:
            path.append(pick(plate.cells[nxt]))
        last, cell = cell, nxt
    return letters


def reach(plate, a, u, tuple_):
    """Largest x on the straight push y = 2aS+u from the spine, by exact slices."""
    y = Q(2*a*plate.S+u)
    line = [(0, 1, y), (0, -1, -y)]
    left, _ = plate.parts(Q(-1), Q(1))
    goal = left[plate.locate(0, 0, [(0, 4*i) for i in tuple_])]
    seen = {c for c in left if left[c] == goal and clip(plate.cells[c], line)}
    queue = deque(seen)
    nbr = {}
    for (c, d), p in plate.links.items():
        if clip(p, line):
            nbr.setdefault(c, []).append(d)
            nbr.setdefault(d, []).append(c)
    while queue:
        for d in nbr.get(queue.popleft(), ()):
            if d not in seen:
                seen.add(d)
                queue.append(d)
    return max(p[0] for c in seen for p in clip(plate.cells[c], line))


def strand_window(plate, r, i, x):
    """Plate positions y open to display r on the active strand of i at x."""
    row = plate.tables[r][0]
    before = sum(1 for j in row[:i-1] if j)
    first = len(row)+7*before
    line = [(1, 0, x), (-1, 0, -x)]
    spans = []
    for s in range(first, first+5):
        poly = clip(plate.box, plate.planes(r, (s,)) or [(0, 0, -1)])
        poly = clip(poly, line)
        if poly:
            spans.append((min(p[1] for p in poly), max(p[1] for p in poly)))
    spans.sort()
    for (_, b), (c, _) in zip(spans, spans[1:]):
        need(c <= b, 'split window')
    return spans[0][0], max(s[1] for s in spans)


def main(big=False):
    rng = random.Random(5)
    families = []
    for n in (1, 2, 3):
        rows = list(injections(n))
        families += [((r,),) for r in rows]
    two = list(injections(2))
    families += [(p,) for p in product(two, repeat=2)]
    families += [(p,) for p in product(injections(1), repeat=3)]
    pairs = [((r,), (s,)) for r in two for s in two]
    pairs += [((r,), (s,)) for r in two for s in injections(1)]
    if not big:
        pairs = rng.sample(pairs, 12)
    else:
        three = list(injections(3))
        families += [(tuple(rng.choice(three) for _ in range(2)),) for _ in range(60)]
        families += [(tuple(rng.choice(two) for _ in range(3)),) for _ in range(60)]
        pairs += [(tuple(rng.choice(two) for _ in range(2)),
                   tuple(rng.choice(two) for _ in range(2))) for _ in range(25)]
    letters = 0
    for done, tables in enumerate(families+pairs):
        plate = Plate(tables)
        left = audit(plate)
        need(loops(plate) == expected_loops(plate), 'extra part or loop')
        letters += play(plate, left, rng, 300)
    print('plates with one display', len(families), 'with two displays', len(pairs))
    print('strands, seats, prices, parts and loops agree with the rules on all of them')
    print('random plays decoded to', letters, 'legal letters at full price')

    swap, same = (2, 1), (1, 2)
    for label, make in (
            ('offsets left out', lambda: Plate((((2, 1),),), flat=True)),
            ('two inputs with one output', lambda: Plate((((1, 1),),))),
            ('clearance 2', lambda: Plate((((2, 1),),), delta=Q(2)))):
        try:
            audit(make())
        except Broken as why:
            print('control, %s: rejected, %s' % (label, why))
        else:
            raise AssertionError(label)

    # hidden_parts.md, Theorem 4.
    one = Plate((((2, 1),),))
    print('pose y=0, p=2 of Theorem 4(1) at the first lane is legal:',
          one.locate(0, 0, [(2, 4)]) is not None)
    assert one.locate(0, 0, [(2, 4)]) is None
    for n in range(2, 5):
        for m in range(1, n):
            p = Plate(((tuple(range(1, n+1)),),))
            for i in range(1, n+1):
                assert (reach(p, 0, 4*(n-m)-1, (i,)) >= 2+4*n) == (i <= m)
    print('one display: the push of Theorem 4(2) tells i <= m for n up to 4')
    both = Plate(((same,), (swap,)))
    far = [reach(both, 0, 3, (2, i)) for i in (1, 2)]
    print('visible reading 2, hidden 1 or 2: the push y=3 stops at x =',
          *map(str, far), 'where a pass needs 10')
    assert far[0] == far[1] < 10
    for n in (2, 3, 4):
        ident = tuple(range(1, n+1))
        turn = ident[1:]+ident[:1]
        p = Plate(((turn,),)) if n > 2 else one
        q = Plate(((ident,),))
        for x in (Q(t, 16) for t in range(16, 16*(p.L-1)+1)):
            low = strand_window(q, 0, 1, x)[0]
            high = strand_window(q, 0, n, x)[1]
            for i in ident:
                a, b = strand_window(p, 0, i, x)
                assert a <= low and high <= b
    print('visible readings 1 and n: the plate window never depends on a hidden i')


if __name__ == '__main__':
    import sys
    main('big' in sys.argv)
