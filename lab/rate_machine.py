"""Certified finite comparisons of all reduced words through rational polytopes.

Use Gate objects with one meter and zero-based labels in this module.
The dual method samples the dual variables of the left gate and the poses
of the right gate. The residual method compares two sampled pose machines.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import ceil, lcm
import json

if __package__:
    from .convex_words import Gate
    from .signed_gates import Machine
else:
    from convex_words import Gate
    from signed_gates import Machine


def gate(windows, weights, rail=1):
    return Gate(windows, [weights], [rail])


def support_samples(vertices, n):
    """Denominator-n mixtures using at most d+1 vertices."""
    d = len(vertices[0])
    result = set()
    for k in range(1, min(len(vertices), d+1, n)+1):
        for simplex in combinations(vertices, k):
            for cuts in combinations(range(1, n), k-1):
                parts = [b-a for a, b in zip((0,)+cuts, cuts+(n,))]
                result.add(tuple(Q(sum(u*v for u, v in zip(parts, col)), n) for col in zip(*simplex)))
    return sorted(result)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def norm(weights, x, y):
    return sum(c*abs(u-v) for c, u, v in zip(weights, x, y))


class Mesh:
    def __init__(self, model, n):
        if len(model.rail) != 1 or type(n) is not int or n < 1:
            raise ValueError('Use a one-meter gate and a positive integer mesh order')
        self.n = n
        self.windows = model.windows
        self.c = model.prices[0]
        self.rail = model.rail[0]
        self.poses = [support_samples(w, n) for w in self.windows]
        self.spans = [[(min(col), max(col)) for col in zip(*w)] for w in self.windows]
        self.cost = {}
        self.forces = {}

    def sign(self, a, b, i):
        """The travel direction is forced when projections do not cross."""
        l, h = self.spans[a][i]
        r, k = self.spans[b][i]
        return 1 if h <= r else -1 if k <= l else 0

    def slopes(self, a, b):
        if (a, b) not in self.forces:
            rows = []
            for i, c in enumerate(self.c):
                s = self.sign(a, b, i)
                rows.append((c*s,) if s else tuple(c*Q(2*j-self.n, self.n)
                                                   for j in range(self.n+1)))
            self.forces[a, b] = tuple(product(*rows))
        return self.forces[a, b]

    def error(self, a, b):
        """Upper bounds per internal transition for primal and dual rounding."""
        if (a, b) not in self.cost:
            active = [i for i in range(len(self.c)) if not self.sign(a, b, i)]
            prices = [c if i in active else 0 for i, c in enumerate(self.c)]
            primal = dual = Q(0)
            for z in (a, b):
                w = self.windows[z]
                diam = max((norm(prices, x, y) for x, y in combinations(w, 2)), default=Q(0))
                primal += diam*Q(min(len(w), len(self.c)+1), 4*self.n)
                dual += sum((self.spans[z][i][1]-self.spans[z][i][0])*self.c[i]
                            for i in active)*Q(1, 2*self.n)
            self.cost[a, b] = self.cost[b, a] = (primal, dual)
        return self.cost[a, b]


@dataclass
class Graph:
    # (source, target, letter, lower charge, upper charge). Vertex 0 starts.
    edges: list
    finish: list

    def price(self, word):
        """Bounds on the directed difference for one odd reduced word."""
        if not len(word) % 2:
            raise ValueError('Expected an odd word')
        totals = []
        for side in (3, 4):
            best = {0: Q(0)}
            for letter in word:
                nxt = {}
                for edge in self.edges:
                    u, v, a = edge[:3]
                    if u in best and a == letter:
                        cost = best[u]+edge[side]
                        if v not in nxt or cost > nxt[v]:
                            nxt[v] = cost
                best = nxt
            if not best:
                raise ValueError('Invalid labels or unreduced word')
            totals.append(max(cost+self.finish[v] for v, cost in best.items()))
        return tuple(totals)


def build(left, right, method, max_states=None):
    """Construct the reachable comparison graph. Letter IDs start at zero."""
    if len(left.windows) != len(right.windows):
        raise ValueError('Use the same nonempty label set on both sides')
    if method not in ('dual', 'residual'):
        raise ValueError('Method must be dual or residual')
    letters = range(len(left.windows))
    rail = left.rail-right.rail
    home = (0,)*len(right.c)

    @lru_cache(None)
    def minimum(a, incoming, outgoing):
        weights = tuple(i-j for i, j in zip(incoming, outgoing))
        return min(dot(weights, x) for x in left.windows[a])

    if method == 'dual':
        initial = (-1, left.c, home)
        end = tuple(-x for x in left.c)

        def stop(a, p, y):
            return 2*rail+minimum(a, p, end)-dot(right.c, y)

        def advance(a, p, y, b):
            err = 0 if a < 0 else left.error(a, b)[1]+right.error(a, b)[0]
            for out in (left.c,) if a < 0 else left.slopes(a, b):
                value = rail if a < 0 else rail+minimum(a, p, out)
                for z in right.poses[b]:
                    cost = value-norm(right.c, y, z)
                    yield (b, out, z), cost, cost+err
    else:
        l = Machine(left.poses, left.c, left.rail)
        r = Machine(right.poses, right.c, right.rail)
        initial = (-1, l.start, r.start)

        def stop(a, p, y):
            return l.finish(p)-r.finish(y)

        def advance(a, p, y, b):
            (u, x), (v, z) = l.step(p, b), r.step(y, b)
            low = 0 if a < 0 else left.error(a, b)[0]
            high = 0 if a < 0 else right.error(a, b)[0]
            yield (b, u, v), x-z-low, x-z+high

    states, ids = [initial], {initial: 0}
    edges, finish = [], []
    for i, (a, p, y) in enumerate(states):
        finish.append(stop(a, p, y) if i else None)
        for b in letters:
            if b != a:
                for child, low, high in advance(a, p, y, b):
                    if child not in ids:
                        if max_states is not None and len(states) >= max_states:
                            raise ValueError('State limit reached before certification')
                        ids[child] = len(states)
                        states.append(child)
                    edges.append((i, ids[child], b, low, high))
    minimum.cache_clear()
    return Graph(edges, finish)


def extrema(graph, side):
    """Signed asymptotic and uniform rates. All noninitial vertices can stop."""
    size = len(graph.finish)
    scale = 1
    for e in graph.edges:
        scale = lcm(scale, e[side].denominator)
    for c in graph.finish[1:]:
        scale = lcm(scale, c.denominator)
    edges = [(e[0], e[1], int(e[side]*scale)) for e in graph.edges]
    ends = [None]+[int(c*scale) for c in graph.finish[1:]]

    def step(row):
        nxt = [None]*size
        for u, v, weight in edges:
            if row[u] is not None:
                val = row[u]+weight
                if nxt[v] is None or nxt[v] < val:
                    nxt[v] = val
        return nxt

    # Karp's cycle formula with arbitrary starts and unreachable states skipped.
    last = [0]*size
    for _ in range(size):
        last = step(last)
    row, bound = [0]*size, [None]*size
    for k in range(size):
        for v, x in enumerate(row):
            if x is not None and last[v] is not None:
                value = Q(last[v]-x, (size-k)*scale)
                if bound[v] is None or value < bound[v]:
                    bound[v] = value
        row = step(row)
    limit = max((x for x in bound if x is not None), default=None)

    # A longer odd path repeats a vertex with the same parity, so cannot
    # beat both a shorter odd path and the maximum cycle mean.
    row, best = [0]+[None]*(size-1), limit
    for k in range(1, 2*size):
        row = step(row)
        if not any(x is not None for x in row):
            break
        if k % 2:
            val = Q(max(x+ends[v] for v, x in enumerate(row) if x is not None), k*scale)
            if best is None or val > best:
                best = val
    return limit, best


def period(graph, mean):
    """Extract a reachable cycle at the lower mean returned by extrema(g, 3)."""
    if mean is None:
        return None
    size = len(graph.finish)
    height = [Q(0)]*size
    incoming = [[] for _ in range(size)]
    for _ in range(size-1):
        changed = False
        for u, v, _, c, _ in graph.edges:
            candidate = height[u]+c-mean
            if height[v] < candidate:
                height[v] = candidate
                changed = True
        if not changed:
            break
    outgoing = [0]*size
    parent = {}
    for u, v, a, c, _ in graph.edges:
        parent.setdefault(v, (u, a))  # first discovery in build()
        if height[u]+c-mean > height[v]:
            raise ValueError('Mean is too small')
        if height[u]+c-mean == height[v]:
            incoming[v].append((u, a))
            outgoing[u] += 1
    # Repeatedly discard sinks in the tight-edge graph.
    queue = [v for v in range(size) if not outgoing[v]]
    for v in queue:
        for u, _ in incoming[v]:
            outgoing[u] -= 1
            if not outgoing[u]:
                queue.append(u)
    nxt = {u: (v, a) for v in range(size) if outgoing[v] for u, a in incoming[v]}
    if not nxt:
        raise ValueError('Mean is too large')
    v = next(iter(nxt))
    position, letters = {}, []
    while v not in position:
        position[v] = len(letters)
        v, a = nxt[v]
        letters.append(a)
    loop = tuple(letters[position[v]:])
    stem = []
    while v:
        v, a = parent[v]
        stem.append(a)
    return tuple(reversed(stem)), loop


def compare(left, right, order, method='dual', max_states=None):
    """Rational brackets on max absolute discrepancy per crossing.

    Set method='both' to intersect bounds from the two graph constructions.
    The long-word statistic is undefined for a single opening.
    """
    x, y = Mesh(left, order), Mesh(right, order)
    methods = ('dual', 'residual') if method == 'both' else (method,)
    sizes, result = {}, {}
    for name in methods:
        directions = []
        sizes[name] = []
        for a, b in ((x, y), (y, x)):
            g = build(a, b, name, max_states)
            sizes[name].append([len(g.finish), len(g.edges)])
            lo = extrema(g, 3)
            hi = lo if all(e[3] == e[4] for e in g.edges) else extrema(g, 4)
            directions.append((lo, hi))
        for j, key in enumerate(('asymptotic', 'uniform')):
            if directions[0][0][j] is None:
                result[key] = None
                continue
            low = max([Q(0)] + [pair[0][j] for pair in directions])
            high = max(pair[1][j] for pair in directions)
            if key in result:
                low, high = max(low, result[key][0]), min(high, result[key][1])
            if low > high:
                raise ArithmeticError('Disjoint enclosures')
            result[key] = low, high
    return dict(result, states_and_edges=sizes)


def order_for(left, right, tolerance, method='dual'):
    """A sufficient mesh order from transition bounds before building the graph."""
    if isinstance(tolerance, float) or Q(tolerance) <= 0:
        raise ValueError('Use a positive rational tolerance')
    if method not in ('residual', 'dual', 'both') or len(left.windows) != len(right.windows):
        raise ValueError('Use matching labels and a supported method')
    x, y = Mesh(left, 1), Mesh(right, 1)
    dual = residual = Q(0)
    for a, b in combinations(range(len(left.windows)), 2):
        pose_x, force_x = x.error(a, b)
        pose_y, force_y = y.error(a, b)
        dual = max(dual, pose_x+force_y, pose_y+force_x)
        residual = max(residual, pose_x+pose_y)
    bound = {'dual': dual, 'residual': residual, 'both': min(dual, residual)}
    return max(1, ceil(bound[method]/Q(tolerance)))


def demo(name):
    if name == 'transient':
        return (gate([[(0, 1), (2, 1)], [(2, 0)]], [1, 1]),
                gate([[(1, 0)], [(2, 0)]], [1, 1]))
    b = [(Q(2, 3), 0)]
    return (gate([[(0, 2)], b], [1, 1]), gate([[(0, 2), (2, 1)], b], [1, 1]))


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--example', choices=['transient', 'drift'], default='transient')
    cli.add_argument('--method', choices=['dual', 'residual', 'both'], default='both')
    choice = cli.add_mutually_exclusive_group()
    choice.add_argument('--order', type=int, default=3)
    choice.add_argument('--tolerance', type=Q)
    cli.add_argument('--max-states', type=int)
    args = cli.parse_args()
    gates = demo(args.example)
    order = args.order if args.tolerance is None else order_for(*gates, args.tolerance, args.method)
    bounds = compare(*gates, order, args.method, args.max_states)
    print(json.dumps(dict(order=order, **bounds), default=str))
