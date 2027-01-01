"""One dial for any sequence of edge additions on persistent vertices."""
from argparse import ArgumentParser
from fractions import Fraction as F

if __package__:
    from .test_stable_diagrams import Stable
else:
    from test_stable_diagrams import Stable


def compress(n, links):
    """Return a station ordering, adjacent merger times, and anchored cycle births."""
    if type(n) is not int or n < 1:
        raise ValueError('Use a nonempty vertex set')
    parts = {i: ([i], []) for i in range(n)}
    cycles = []
    for a, b, t in sorted(links, key=lambda e: e[2]):
        if not all(type(i) is int for i in (a, b, t)) or not (0 <= a < n and 0 <= b < n and t >= 0):
            raise ValueError('Use existing vertices and nonnegative integer times')
        if parts[a] is parts[b]:
            cycles.append((a, t))
        else:
            left, ltimes = parts[a]
            right, rtimes = parts[b]
            merged = left+right, ltimes+[t]+rtimes
            for v in merged[0]:
                parts[v] = merged
    order, bridges = [], []
    for i, (block, times) in parts.items():
        if i == block[0]:
            if order:
                bridges.append(None)
            order.extend(block)
            bridges.extend(times)
    return order, bridges, cycles


def build(n, links):
    links = tuple(links)
    order, bridges, cycles = compress(n, links)
    levels = sorted({0, *(t for _, _, t in links)})
    rank = {t: i for i, t in enumerate(levels)}
    step = len(levels)
    gap = 2*step
    scale = 4*(n+2)*gap
    fixed = [scale//2+(i+1)*gap for i in range(n)]
    high = [(n-i+1)*gap for i in range(n)]
    y = [v+j for v in fixed for j in (0, 1)]
    z = [v-j for v in high for j in (step, 0)]
    marks = {v: 2*i for i, v in enumerate(order)}
    # A permanent path A_i to B_i, followed by the additional loop arms.
    for v, t in [(v, 0) for v in order]+cycles:
        i = marks[v]//2
        y.append(scale-fixed[i]-1)
        z.append(scale-high[i]+rank[t])
    # Each joining arm begins as a leaf on the right station.
    for i, t in enumerate(bridges):
        if t is not None:
            y.append(scale-fixed[i+1])
            z.append(scale-high[i]+step+rank[t])
    model = Stable([[F(v, scale) for v in row] for row in (y, z)])
    caps = {t: model.caps(F(1, 2), [1+F(1, 2*scale), 1+F(2*j+1, 2*scale)])
            for t, j in rank.items()}
    return model, caps, marks, F(1, scale)


def axes(path):
    return [(x, y-3*z, y-6*z) for x, y, z in path]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('links', type=int, nargs='*', help='triples of two stations and activation time')
    args = parser.parse_args()
    if len(args.links) % 3:
        parser.error('Use triples')
    model, caps, marks, margin = build(args.n, zip(*[iter(args.links)]*3))
    print('stages', model.n, 'cells', sum(1 for _ in model.cells()), 'error below', margin)
    print('station stages', marks)
    for t, cost in caps.items():
        print('time', t, 'limits', *cost)
