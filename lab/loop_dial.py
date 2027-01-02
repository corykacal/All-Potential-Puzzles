"""One cap for a divisor chain, or two caps for the gcd of a contiguous block.

Stage 0 is the common base. See research/spaces/loop_dial.md for the normalization.
"""
from argparse import ArgumentParser
from dataclasses import dataclass, replace
from itertools import combinations
from math import isqrt


def edge(a, b):
    return (a, b) if a < b else (b, a)


def graph(vertices, edges):
    adj = {v: set() for v in vertices}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


class Circuit:
    """Each directed signal edge represents a power of the marked loop."""

    def __init__(self):
        self.count = 2
        self.zeros = set()
        self.triangles = []

    def new(self):
        self.count += 1
        return self.count - 1

    def transfer(self, signal, p, q):
        a, b = signal
        self.zeros.update((edge(a, p), edge(b, q)))
        self.triangles.extend(((a, b, p), (p, b, q)))
        return p, q

    def copy(self, signal):
        return self.transfer(signal, self.new(), self.new())

    def add(self, first, second):
        p, q, r = self.new(), self.new(), self.new()
        self.transfer(first, p, q)
        # Reverse the second transfer, keeping diagonals distinct even for doubling.
        self.transfer(second[::-1], r, q)
        self.triangles.append((p, q, r))
        return p, r

    def multiply(self, signal, factor):
        acc = signal
        for bit in bin(factor)[3:]:
            acc = self.add(acc, acc)
            if bit == '1':
                signal = self.copy(signal)
                acc = self.add(acc, signal)
        return acc

    def pack(self, high):
        """Greedy harmonious coloring with predetermined high-high pairs."""
        edges = {edge(a, b) for t in self.triangles for a, b in combinations(t, 2)}
        adj = graph(range(self.count), edges)
        colors = dict(high)
        used = {edge(high[a], high[b]) for a, b in edges if a in high and b in high}
        capacity = 1 + isqrt(self.count - 1)
        load = []
        offset = max(high.values()) + 1
        low = sorted(set(adj)-set(high), key=lambda v: (-len(adj[v]), v))
        for v in low:
            avoid = {colors[w] for u in adj[v] for w in (adj[u] | {u}) if w in colors}
            near = [colors[u] for u in adj[v] if u in colors]
            for i, count in enumerate(load):
                c = i + offset
                if count < capacity and c not in avoid and all(edge(x, c) not in used for x in near):
                    break
            else:
                c = offset + len(load)
                i = len(load)
                load.append(0)
            load[i] += 1
            colors[v] = c
            used.update(edge(c, x) for x in near)
        if len(used) != len(edges) or any(a == b for a, b in used):
            raise AssertionError('Two circuit graph edges were identified')
        return colors, used


def fixed_rows(n, edges, triangles, rooted):
    """Recognize the support complex before filtering the root triangles."""
    yield (1,)*n, 3
    vertices = range(1, n)
    nbr = graph(vertices, edges)
    root_link = graph(vertices, rooted)
    links = {i: set() for i in vertices}
    for t in triangles:
        for i in t:
            links[i].add(tuple(j for j in t if j != i))
    for v in vertices:
        outside = set(vertices) - nbr[v] - {v}
        if outside:
            yield tuple(3 if i == v else int(i in outside) for i in range(n)), 3
        deny = nbr[v] - root_link[v]
        if deny:
            yield tuple(2 if i in (0, v) else int(i in deny) for i in range(n)), 4
        adj = graph(sorted(nbr[v]), links[v])
        groups = []
        for x in adj:
            avoid = adj[x] | {y for z in adj[x] for y in adj[z]}
            for group in groups:
                if group.isdisjoint(avoid):
                    group.add(x)
                    break
            else:
                groups.append({x})
        # Every two classes induce a matching, testable in two directions.
        for group in groups:
            if len(group) >= 2:
                yield tuple(2 if i == v else int(i in group) for i in range(n)), 3
        for a, b in combinations(groups, 2):
            order = {x: i for i, x in enumerate(sorted(a), 1)}
            pos = {y: next((order[x] for x in adj[y] & a), 0) for y in b}
            if len(a)*len(b) == sum(j > 0 for j in pos.values()):
                continue
            if not any(pos.values()):
                yield tuple(2 if i == v else int(i in a or i in b) for i in range(n)), 3
                continue
            m = len(a) + 1
            for sign in (-1, 1):
                w = [0]*n
                w[v] = 4*m
                for x in a:
                    w[x] = m + sign*order[x]
                for y in b:
                    w[y] = m - sign*pos[y]
                yield tuple(w), 6*m


@dataclass(frozen=True)
class Dial:
    n: int
    marked: tuple
    edges: frozenset
    triangles: frozenset
    gates: tuple
    fixed: tuple
    forward: tuple
    reverse: tuple
    scale: int

    def rows(self, stop, start=0):
        """Pass gates with zero-based indices in [start, stop)."""
        if not all(type(i) is int and 0 <= i <= len(self.gates) for i in (start, stop)):
            raise ValueError('Limits must be integer positions within the list')
        extra = ((self.forward, 2*self.scale + stop),)
        if self.reverse:
            extra += ((self.reverse, 3*self.scale - start),)
        elif start:
            raise ValueError('A single dial selects prefixes')
        return self.fixed + extra

    def trimmed(self):
        """Greedy set cover of rejected pairs and triples for small instances."""
        cases = [s for size in (2, 3) for s in combinations(range(self.n), size)]
        masks = [sum(1 << j for j, s in enumerate(cases) if sum(w[i] for i in s) > b)
                 for w, b in self.fixed[1:]]
        chosen = [self.fixed[0]]  # cardinality bound
        while masks:
            j = max(range(len(masks)), key=lambda i: masks[i].bit_count())
            mask = masks[j]
            if not mask:
                break
            chosen.append(self.fixed[j+1])
            masks = [m & ~mask for m in masks]
        return replace(self, fixed=tuple(chosen))


def compile_dial(values, interval=False):
    """Default: strict descending divisor chain. Interval: arbitrary positive list."""
    values = tuple(values)
    if not values or any(type(x) is not int or x <= 0 for x in values):
        raise ValueError('Supply a nonempty list of positive orders')
    if not interval and any(a <= b or a % b for a, b in zip(values, values[1:])):
        raise ValueError('Each next order must be a proper divisor')
    c = Circuit()
    x = (0, 1)
    if interval:
        # Reassign the computed powers to the requested order after synthesis.
        outputs = [None]*len(values)
        prev = 0
        for i in sorted(range(len(values)), key=values.__getitem__):
            d = values[i]
            if not prev:
                acc = c.multiply(x, d)
            elif d == prev:
                acc = c.copy(acc)
            else:
                x = c.copy(x)
                acc = c.add(acc, c.multiply(x, d-prev))
            prev = d
            outputs[i] = acc
    else:
        outputs = []
        prev = 1
        for d in reversed(values):
            x = c.multiply(x, d // prev)
            outputs.append(x)
            prev = d
        outputs.reverse()

    r = len(outputs)
    k = 1 + isqrt(r-1)
    width = (r + k-1) // k
    high, ports = {}, []
    for j, out in enumerate(outputs):
        a, b = c.new(), c.new()
        # Shift a partially occupied last block so that its last index is r-1.
        high[a], high[b] = 1 + j//k, 1 + width + j-min(k*(j//k), r-k)
        ports.append(c.transfer(out, a, b))
    colors, raw = c.pack(high)
    n = max(colors.values()) + 1

    def face(t):
        return tuple(sorted(colors[x] for x in t))

    def weights(reverse):
        w = [r]+[0]*(n-1)
        for i in range(width):
            a = min(k*i, r-k)
            w[1+i] = k + (r-k-a if reverse else a)
        for j in range(k):
            w[1+width+j] = r-k+1 + (k-1-j if reverse else j)
        return tuple(w)

    gates = tuple((0,) + face(t) for t in ports)
    zeros = {face(t) for t in c.zeros}
    triangles = {face(t) for t in c.triangles}
    edges = raw | {(0, i) for i in range(1, n)}
    rooted = zeros | {g[1:] for g in gates}
    fixed = tuple(fixed_rows(n, raw, triangles, rooted))
    triangles.update((0,) + t for t in zeros)
    return Dial(n, (0, colors[0], colors[1], 0), frozenset(edges), frozenset(triangles),
                gates, fixed, weights(False), weights(True) if interval else (), r)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("orders", type=int, nargs="+")
    parser.add_argument("--interval", action="store_true")
    parser.add_argument("--trim", action="store_true", help="remove redundant fixed rows on small inputs")
    args = parser.parse_args()
    panel = compile_dial(args.orders, args.interval)
    if args.trim:
        panel = panel.trimmed()
    print(panel.n, 'stages,', len(panel.edges), 'edges,', len(panel.triangles), 'fixed triangles')
    print(len(panel.fixed), 'fixed additive rows plus horizontal control')
    print('Marked loop', panel.marked)
    for i, (order, triangle) in enumerate(zip(args.orders, panel.gates)):
        print(i, triangle, 'kills power', order)
