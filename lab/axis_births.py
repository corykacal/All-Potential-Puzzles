"""One horizontal budget selects station births, mergers and cycles in 3D."""
from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import pairwise
from math import isqrt, lcm

if __package__:
    from .axis_graph import compress
    from .test_stable_diagrams import Cell, Stable
else:
    from axis_graph import compress
    from test_stable_diagrams import Cell, Stable


@dataclass(frozen=True)
class Narrow(Cell):
    capacity: F = F(1)

    def slacks(self, point):
        return super().slacks(point)+(point[0]-self.m+self.capacity,)


class BirthBoard(Stable):
    """The two rows select a fixed graph. Window widths select the active vertices."""
    def __init__(self, rows, scale, births, edges):
        super().__init__([[F(x, scale) for x in row] for row in rows])
        self.scale = scale
        self.births = tuple(births)
        self.edges = tuple(edges)
        levels = sorted({0, *births})
        # Tabulate edges by the last grade at which both endpoints are dormant.
        prev = {b: a for a, b in pairwise(levels)}
        dormant = {t: [] for t in levels}
        for i, j in edges:
            b = min(births[i], births[j])
            if b:
                dormant[prev[b]].append((births[i], births[j]))
        self.units = units = {}
        next_size = 0
        for t in reversed(levels):
            # Earlier dormant pairs already satisfy the next cut.
            size = max([next_size]+[units[a]+units[b] for a, b in dormant[t]])+1
            units[t] = next_size = size
        peak = units[0]
        self.cut = {b: F(4*units[t]-3, 4*peak) for b, t in prev.items()}
        self.widths = tuple(F(units[b], peak) for b in births)
        self.rate = 4*self.n*peak
        self.margin = min(F(1, scale), F(1, 2*peak))
        fixed = [1+F(1, 2*scale)]*2
        self.limits = {t: self.caps(F(2*units[t]-1, 2*peak), fixed) for t in levels}

    def cells(self):
        for cell in super().cells():
            if cell.ramp:
                yield cell
            else:
                sign = (cell.branch > 0)-(cell.branch < 0)
                adjusted = replace(cell, branch=sign*self.rate)
                yield Narrow(**vars(adjusted), capacity=self.widths[cell.z0//self.height])

    def canonical(self, u):
        """Canonical path for actual horizontal savings in the narrower slots."""
        if len(u) != self.n or any(not 0 <= x <= w for x, w in zip(u, self.widths)):
            raise ValueError('Outside a stage capacity')
        path = super().canonical(u)
        for i, x in enumerate(u):
            diff = min(1, self.rate*x)-min(1, 4*self.n*x)
            for j, row in enumerate(self.rows):
                index = i*self.height+3+2*j
                a, b, c = path[index]
                path[index] = (a, b+row[i]*diff, c)
        return path

    def decode(self, u):
        """One continuous formula for all grades, given affordable extracted savings."""
        if len(u) != self.n or any(not 0 <= x <= w for x, w in zip(u, self.widths)):
            raise ValueError('Outside a stage capacity')
        total, delta = sum(u), F(1, self.rate)
        mass = [max(0, x-delta)*(max(0, self.cut[b]-total) if b else 1)
                for x, b in zip(u, self.births)]
        full = sum(mass)
        if not full:
            raise ValueError('No decodable stage')
        return tuple(x/full for x in mass)


def _fan(events, reusable):
    """Compare existing bridges against a fan for simultaneous loops."""
    if not events:
        return 0

    def size(p):
        return 1+p+sum((count+p-1)//p for count in events.values())

    best = min(range(1, max(events.values())+1), key=size)
    if len(reusable) == sum(events.values()) and len(reusable) <= size(best):
        return 0
    return best


def build(births, links):
    """Return the stable board and station indices for (end, end, birth) triples."""
    births, links = tuple(births), tuple(links)
    if any(type(t) is not int or t < 0 for t in births):
        raise ValueError('Use nonnegative integer station times')
    n = len(births)
    order, bridges, cycles = compress(n, links)
    if any(t < max(births[a], births[b]) for a, b, t in links):
        raise ValueError('Both stations must be present before or at edge birth')
    # Station i and its satellite stages are expensive in row one.
    extra = [Counter() for _ in order]
    positions = {v: i for i, v in enumerate(order)}
    for v, t in cycles:
        extra[positions[v]][t] += 1
    reuse = [[] for _ in order]
    for i, events in enumerate(extra):
        for t, count in events.items():
            neighbor = next((j for j in (i-1, i) if 0 <= j < n-1 and
                             bridges[j] is not None and bridges[j] <= t), None)
            if neighbor is not None:
                reuse[i].extend([(neighbor, t)]*count)
    fan = [_fan(c, pairs) for c, pairs in zip(extra, reuse)]
    gap = max(2, 1+max(fan))
    scale = 4*(n+2)*gap
    f = [5*scale//8+(i+1)*gap for i in range(n)]
    h = [(n-i+1)*gap for i in range(n)]
    y, z, stages = f.copy(), h.copy(), [births[v] for v in order]
    arms = []
    for i, p in enumerate(fan):
        if p:
            arms.append(list(range(len(stages), len(stages)+p)))
            for j in range(1, p+1):
                y.append(f[i]+j)
                z.append(h[i]+1)
                stages.append(min(extra[i]))
        else:
            arms.append([])

    pairs = []

    def connector(first, second, t, targets):
        pairs.extend((a, len(stages)) for a in targets)
        y.append(scale-first)
        z.append(scale-second)
        stages.append(t)

    def bridge(i, t):
        connector(f[i+1], h[i], t, (i, i+1))

    for i, t in enumerate(bridges):
        if t is not None:
            bridge(i, t)
    for i, p in enumerate(fan):
        if not p:
            for j, t in reuse[i]:
                bridge(j, t)
            continue
        # One tree connector. Each additional connector adds one cycle per arm used.
        connector(f[i]+p, h[i]+1, min(extra[i]), [i]+arms[i])
        for t, count in extra[i].items():
            for start in range(0, count, p):
                r = min(p, count-start)
                connector(f[i]+r, h[i]+1, t, [i]+arms[i][:r])
    return BirthBoard((y, z), scale, stages, pairs), positions


def bouquet(cycles, time=1):
    """Fewest stages for a point opening into a bundle of simultaneous loops."""
    if type(cycles) is not int or cycles < 1 or type(time) is not int or time < 0:
        raise ValueError('Use a positive cycle count and nonnegative opening time')
    n = _size(cycles)
    degree = 1+cycles-(n-2)*(n-3)//2
    costs = [16]*degree+[18]*(n-1-degree)+[23]
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)
             if costs[i]+costs[j] <= 40]
    return BirthBoard((costs, [0]*n), 40, [0]+[time]*(n-1), pairs)


def _size(cycles):
    return 2+(1+isqrt(8*cycles-1))//2


def disjoint(cycles, births):
    """Stage-optimal disjoint bouquets. Each component arrives in one burst."""
    cycles, births = tuple(cycles), tuple(births)
    if not cycles or len(cycles) != len(births):
        raise ValueError('Give one birth time per component')
    if any(type(t) is not int or t < 0 for t in births):
        raise ValueError('Use nonnegative integer times')
    if any(type(b) is not int or b < 1 for b in cycles):
        raise ValueError('Each component must have at least one loop')
    s = max(range(len(cycles)), key=lambda i: 3+isqrt(4*cycles[i]-1)-_size(cycles[i]))
    dense = bouquet(cycles[s])
    others = [i for i in range(len(cycles)) if i != s]
    if not others:
        return BirthBoard(([int(40*x) for x in dense.rows[0]], [16]*dense.n),
                          40, [births[s]]*dense.n, dense.edges), {s: 0}
    board, marks = build([births[i] for i in others],
                         [(j, j, births[i]) for j, i in enumerate(others) for _ in range(cycles[i])])
    scale = lcm(board.scale, 40)
    rows = ([int(scale*x) for x in board.rows[0]+dense.rows[0]],
            [int(scale*x) for x in board.rows[1]]+[2*scale//5]*dense.n)
    times = list(board.births)+[births[s]]*dense.n
    pairs = list(board.edges)+[(board.n+i, board.n+j) for i, j in dense.edges]
    positions = {i: marks[j] for j, i in enumerate(others)}
    positions[s] = board.n
    return BirthBoard(rows, scale, times, pairs), positions


if __name__ == '__main__':
    model, marks = build([1, 3, 2], [(0, 0, 1), (1, 1, 3), (1, 2, 4), (0, 2, 5)])
    print('stages', model.n, 'cells', sum(1 for _ in model.cells()), 'error below', model.margin)
    print('station indices', marks)
    print('capacities', *model.widths)
    for t, limits in model.limits.items():
        print('time', t, 'limits', *limits)
