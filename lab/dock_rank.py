"""Build hidden point stations and test them using optimal-play cohomology.

python -B lab/dock_rank.py --entries 3 --link pinched
No meshes or output files. A mask on a private chamber is never merged
with another chamber except at the two complete landing positions.
"""
from argparse import ArgumentParser
from collections import defaultdict, deque
from itertools import combinations
from math import factorial

if __package__:
    from .face_gate import tight
else:
    from face_gate import tight


def links(name):
    """Return numbered control count and the two families of allowed masks."""
    if name == 'pinched':
        base = '135 136 147 148 157 168 237 238 245 246 458 467 '
        def close(extra):
            return {sum(1 << (int(v) - 1) for v in part)
                    for tri in (base + extra).split()
                    for size in range(4) for part in combinations(tri, size)}
        return 8, (close('257 268 358 367'), close('258 267 357 368'))
    k = int(name)
    if not 2 <= k <= 6:
        raise ValueError("Use k from 2 to 6.")
    def gate(parity):
        barred = [sum(1 << (v - 1) for v in row[:-1])
                  for row in tight(k, parity)['forbidden']]
        return {m for m in range(1 << (2*k + 2))
                if all(m & b != b for b in barred)}
    return 2*k + 2, (gate(0), gate(1))


def span(columns):
    """One pivot per nonzero column left after binary elimination."""
    basis = {}
    for col in columns:
        while col:
            p = col.bit_length() - 1
            if p not in basis:
                basis[p] = col
                break
            col ^= basis[p]
    return basis


def signature(faces):
    """All Betti numbers and dimension of H² modulo products of H¹ over F₂."""
    layers = [sorted(f for f in faces if f.bit_count() == d)
              for d in range(1, max(f.bit_count() for f in faces) + 1)]
    def boundary(lo, hi):
        idx = {f: i for i, f in enumerate(lo)}
        return [sum(1 << idx[f ^ (1 << b)] for b in range(f.bit_length())
                    if f >> b & 1) for f in hi]
    ranks = [0] + [len(span(boundary(a, b))) for a, b in zip(layers, layers[1:])] + [0]
    betti = tuple(len(L) - ranks[i] - ranks[i+1] for i, L in enumerate(layers))
    if len(layers) < 3 or not betti[2]:
        return betti, 0
    edges, triangles = layers[1:3]
    equations = span(boundary(edges, triangles))
    cocycles = []
    for i in range(len(edges)):
        if i not in equations:
            x = 1 << i
            for p in sorted(equations):
                if (x & equations[p]).bit_count() % 2:
                    x |= 1 << p
            cocycles.append(x)
    # A triangle ordered a < b < c contributes x(ab)y(bc).
    idx = {e: i for i, e in enumerate(edges)}
    slots = [(idx[t ^ (1 << (t.bit_length()-1))], idx[t ^ (t & -t)])
             for t in triangles]
    cob = [sum(1 << i for i, t in enumerate(triangles) if e & t == e)
           for e in edges]
    cups = [sum(1 << i for i, (a, b) in enumerate(slots)
                if x >> a & y >> b & 1) for x in cocycles for y in cocycles]
    return betti, betti[2] - (len(span(cob + cups)) - len(span(cob)))


def orders(s, faces):
    return sum(factorial(f.bit_count()) * factorial(s - f.bit_count())
               for f in faces if f)


def board(n, s, pair, shared=False):
    """Undirected unit flips. The pulse is above the destination bits."""
    if n < 1:
        raise ValueError('At least one entrance is required.')
    graph = defaultdict(set)
    def chamber(a, b, size, allowed):
        pulse = 1 << size
        old = 2 * pulse
        states = {old, old | pulse} | set(range(1, pulse)) | {pulse | f for f in allowed}
        vertices = {m: (a, b, m) for m in states}
        vertices[old], vertices[pulse - 1] = a, b
        for m, u in vertices.items():
            for bit in range(size + 2):
                high = m | (1 << bit)
                if high != m and high in states:
                    v = vertices[high]
                    graph[u].add(v)
                    graph[v].add(u)
    for i in range(n):
        chamber(('s', i), ('r', 0 if shared else i), 1, {0, 1})
    for r in range(1 if shared else n):
        for j in range(n):
            chamber(('r', r), ('t', j), s, pair[int(not shared and r == j)])
    return graph


def shortest(graph, start):
    cost, count = {start: 0}, {start: 1}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in cost:
                cost[v], count[v] = cost[u] + 1, 0
                queue.append(v)
            if cost[v] == cost[u] + 1:
                count[v] += count[u]
    return {v: (d, count[v]) for v, d in cost.items()}


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--link', choices=['pinched', '2', '3', '4'], default='pinched')
    p.add_argument('--entries', type=int, default=3)
    args = p.parse_args()
    if args.entries < 1:
        p.error('Choose at least one entrance.')
    s, pair = links(args.link)
    for i, faces in enumerate(pair):
        print('diagonal' if i else 'ordinary', 'orders', orders(s, faces),
              'Betti and indecomposable H2', signature(faces))
    for shared in (True, False):
        n = args.entries
        graph = board(n, s, pair, shared)
        values = set()
        for i in range(n):
            result = shortest(graph, ('s', i))
            values.update(result['t', j] for j in range(n))
        print('poses', 1 if shared else n, 'states', len(graph),
              'edges', sum(map(len, graph.values())) // 2, '(flips, orders)', sorted(values))
