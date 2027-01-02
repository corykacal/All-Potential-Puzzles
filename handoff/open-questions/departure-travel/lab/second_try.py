"""Finite price checks for research/departure/second_try.md.

A pose off the entrance is (j, z): progress j/(2N), label mass z_i/N on the
vertices of one simplex, total min(j, 2N-j)/N. The slider follows from z.
Inside one simplex a straight chord on one side of j = N is legal and costs
its coordinate change, so every price found below belongs to a legal path.
"""
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import combinations


def stack(marks, cones, top=1):
    """Spine on the marks; cones are (base simplices, apex mark), private vertices by name."""
    spine = sorted(marks)
    reading = {("s", m): Q(m) for m in spine}
    simplices = [(("s", a), ("s", b)) for a, b in zip(spine, spine[1:])]
    for base, apex, height in cones:
        chain = [m for m in spine if apex <= m <= height]
        for face in base:
            private = tuple(v for v in face if v != 0)
            for v in private:
                reading[v] = Q(height)
            if 0 in face:
                simplices += [private + (("s", a), ("s", b)) for a, b in zip(chain, chain[1:])]
            else:
                simplices.append(private + (("s", apex),))
    return reading, simplices


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total+1):
        for rest in compositions(total-first, parts-1):
            yield (first,)+rest


class Poses:
    def __init__(self, reading, simplices, n):
        self.reading, self.simplices, self.n = reading, simplices, n
        self.cells = {}
        for s in simplices:
            cell = []
            for j in range(1, 2*n):
                for parts in compositions(min(j, 2*n-j), len(s)):
                    cell.append((j, tuple(sorted(((v, c) for v, c in zip(s, parts) if c), key=str))))
            self.cells[s] = cell
        self.at = {}
        for s, cell in self.cells.items():
            for x in cell:
                self.at.setdefault(x, []).append(s)

    def label(self, x):
        mass = sum(c for _, c in x[1])
        return sum(self.reading[v]*c for v, c in x[1])/mass

    def slider(self, x):
        p = min(Q(1), 2-Q(x[0], self.n))
        f = self.label(x)
        return p*f, p*(1-f)

    def chord(self, x, y):
        a, b = dict(x[1]), dict(y[1])
        z = sum(abs(a.get(v, 0)-b.get(v, 0)) for v in set(a) | set(b))
        (h, k), (g, l) = self.slider(x), self.slider(y)
        return Q(abs(x[0]-y[0]), 2*self.n)+Q(z, self.n)+abs(h-g)+abs(k-l)

    def spread(self, seeds, allowed):
        """Cheapest continuation of the seed prices through the allowed poses."""
        best, heap, tick = {}, [], 0
        for x, c in seeds.items():
            heappush(heap, (c, tick, x))
            tick += 1
        while heap:
            c, _, x = heappop(heap)
            if x in best:
                continue
            best[x] = c
            for s in self.at[x]:
                for y in self.cells[s]:
                    if y not in best and allowed(y) and (x[0]-self.n)*(y[0]-self.n) >= 0:
                        tick += 1
                        heappush(heap, (c+self.chord(x, y), tick, y))
        return best


def prefix_price(poses, preset, x):
    """Price of the chosen prefix, or None outside its domain."""
    w, f = Q(min(x[0], 2*poses.n-x[0]), poses.n), poses.label(x)
    q = Q(x[0], 2*poses.n)
    if q <= Q(1, 2):
        return 1+2*abs(f-preset)+3*q
    marks = {r for v, r in poses.reading.items() if v[0] == "s"}
    eta = q-Q(1, 2)
    if preset in marks:
        level = [v for v, _ in x[1] if poses.reading[v] == preset]
        if not level and f < preset:
            return None
        slack = w*abs(f-preset)
    else:
        low = max(m for m in marks if m < preset)
        if not {v for v, _ in x[1]} <= {("s", low), ("s", min(m for m in marks if m > preset))}:
            return None
        slack = max(Q(0), preset-(w*f+1-w), w*f+(1-w)*low-preset)
    return Q(5, 2)+5*eta+2*slack


def prefix_gaps(reading, simplices, preset, n):
    """Count poses with a chosen prefix, and those where a grid path is cheaper
    or where the two prices differ. Differences appear when the chosen midpoint
    is not on the grid."""
    poses = Poses(reading, simplices, n)
    seeds = {x: 1+2*abs(poses.label(x)-preset)+Q(3*x[0], 2*n)
             for x in poses.at if x[0] <= n}
    best = poses.spread(seeds, lambda y: True)
    cheaper, different, checked = 0, 0, 0
    for x, c in best.items():
        p = prefix_price(poses, preset, x)
        if p is not None:
            checked += 1
            cheaper += c < p
            different += c != p
    return checked, cheaper, different


def turning_price(inner, n, drop):
    """Cheapest play that climbs near the top of the long arm, turns at progress
    1-drop/(2n), comes down on the far side of all inner marks, returns to zero
    and finishes. Preset one, apex reading zero."""
    marks = [Q(0)]+sorted(inner)+[Q(1)]
    reading, simplices = stack(marks, [])
    poses = Poses(reading, simplices, n)
    near = {("s", marks[-1]), ("s", marks[-2])}
    far = {("s", marks[0]), ("s", marks[1])}
    seeds = {x: 1+2*(1-poses.label(x))+Q(3, 2) for x in poses.at
             if x[0] == n and {v for v, _ in x[1]} <= near and ("s", marks[-1]) in dict(x[1])}
    best = poses.spread(seeds, lambda y: n <= y[0] <= 2*n-drop)
    ends = [c for x, c in best.items() if x[0] == n
            and {v for v, _ in x[1]} <= far and ("s", marks[0]) in dict(x[1])]
    return min(ends)+Q(3, 2)+4
