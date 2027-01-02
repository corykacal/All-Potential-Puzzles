"""Realize nested supports with a number of fixed slots bounded only by dimension."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm

if __package__:
    from .face_meters import Solid, graded
    from .test_stable_diagrams import Stable
    from .filtration import compile_board, chains, faces, parse, square, turns
else:
    from face_meters import Solid, graded
    from test_stable_diagrams import Stable
    from filtration import compile_board, chains, faces, parse, square, turns


def limits(h, *, grouped=False):
    """Number of support rows for a complex with h colors and largest face size h."""
    return max(1, 2*h*(h-1 if grouped else comb(h, 2)))


def _height(nodes, colors):
    if not nodes or any(not s or len(set(colors[v] for v in s)) != len(s) for s in nodes):
        raise ValueError('Use at least one simplex and distinct colors on each simplex')
    return max(map(len, nodes))


def colored_rows(nodes, colors):
    """Nodes are all nonempty faces of a complex colored injectively on each face."""
    h = _height(nodes, colors)
    if h == 1:
        return [{i: 1 for i in range(len(nodes))}]
    labels = sorted(set(v for s in nodes for v in s))
    size = len(labels)
    code = {v: i+1 for i, v in enumerate(labels)}
    records = [{colors[v]: code[v] for v in s} for s in nodes]
    rows = []
    den = 4*size+4
    for p, q in combinations(range(1, h+1), 2):
        for c in sorted(set(colors[v] for v in labels)):
            for reverse in (False, True):
                row = {}
                for i, s in enumerate(nodes):
                    if len(s) not in (p, q):
                        continue
                    x = records[i].get(c, 0)
                    if reverse and x:
                        x = size+1-x
                    a = x + (1 if reverse else 2*size+3)
                    row[i] = F(a if len(s) == p else den-a, den)
                rows.append(row)
    return rows


def edge_rows(nodes, colors):
    """Four orders separate singletons from edges in a three-colored complex."""
    a, b, c = sorted({colors[v] for face in nodes for v in face})
    labels = sorted({v for face in nodes for v in face})
    rows = []
    for i, (_, mid, high) in enumerate(((a, b, c), (c, b, a), (b, c, a), (a, c, b))):
        order = labels if i < 2 else labels[::-1]
        kept = [v for color in (mid, high) for v in order if colors[v] == color]
        # A middle color needs to win only against a different label of
        # that same color and one lower color. Its first label never does.
        top = len(kept)-1
        score = {v: j for j, v in enumerate(kept)}
        row = {}
        for j, face in enumerate(nodes):
            if len(face) <= 2:
                x = max(score.get(v, 0) for v in face)
                if len(face) == 1 or x != top:
                    row[j] = F(top+1+x if len(face) == 1 else top-x, 2*top+1)
        rows.append(row)
    return rows


def linear_rows(nodes, colors):
    """Separate rank pairs with small denominators. Save two tests in dimension two."""
    h = _height(nodes, colors)
    if h != 3:
        return grouped_rows(nodes, colors, group_size=1)
    # The last two ranks can be tested independently of the singleton/edge orders.
    return edge_rows(nodes, colors) + _rank_rows(nodes, colors, h, 1, omit_edges=True)


def grouped_rows(nodes, colors, *, group_size=None):
    """Compare each lower rank to blocks of higher ranks, all at once by default.

    Scores can grow exponentially in the number of labels of a single color.
    See research/universal/universal_axes.md for the row count and precision tradeoff.
    """
    h = _height(nodes, colors)
    if group_size is None:
        group_size = max(1, h-1)
    if type(group_size) is not int or group_size < 1:
        raise ValueError('Expected a positive integer group size')
    if h == 1:
        return [{i: 1 for i in range(len(nodes))}]
    return _rank_rows(nodes, colors, h, group_size, omit_edges=False)


def _rank_rows(nodes, colors, h, group_size, *, omit_edges):
    palettes = {}
    for v in sorted({v for s in nodes for v in s}):
        palettes.setdefault(colors[v], []).append(v)
    rows = []
    for color in sorted(palettes):
        palette = palettes[color]
        for reverse, order in enumerate((palette, palette[::-1])):
            code = {v: j for j, v in enumerate(order, 1)}
            # A face has at most one label of this color. Absence gives zero.
            values = [sum(code.get(v, 0) for v in s) for s in nodes]
            for p in range(1, h):
                for start in range(p+1, h+1, group_size):
                    if omit_edges and p == 1 and start == 2:
                        continue
                    width = min(h+1-start, group_size)
                    scores = [1]
                    for _ in palette:
                        scores.append(width*scores[-1]+1)
                    scores.reverse()
                    den = 2*width*scores[0]+1
                    if p == h-1 and reverse:
                        # Ensure two top-rank vertices alone exceed the cap.
                        scores = [s+scores[0] for s in scores]
                    row = {}
                    for i, s in enumerate(nodes):
                        score = scores[values[i]]
                        if len(s) == p:
                            row[i] = F(den-width*score, den)
                        elif start <= len(s) < start+width:
                            row[i] = F(score, den)
                    rows.append(row)
    return rows


def flag_rows(board):
    """One exclusion row per node outside a longest chain, without subdivision."""
    n = len(board['controls'])
    if not n:
        raise ValueError('Need at least one stage')
    before = [set() for _ in range(n)]
    compatible = [{i} for i in range(n)]
    for i, j in board['allowed_pairs']:
        before[j].add(i)
        compatible[i].add(j)
        compatible[j].add(i)
    paths = []
    for i in range(n):
        path = max((paths[j] for j in sorted(before[i])), key=len, default=())
        paths.append(path+(i,))
    spine = max(paths, key=len)
    rows = []
    for i in range(n):
        if i not in spine:
            row = {j: F(1, len(spine)) for j in range(n) if j not in compatible[i]}
            row[i] = 1
            rows.append(row)
    return rows


def with_grades(rows, births, levels, height):
    """A valid support uses at most height stages, irrespective of total size."""
    rows = list(rows)
    fixed = [1]*len(rows)
    scales = []
    for j, column in enumerate(zip(*levels)):
        values = sorted(set(column))
        scale = {v: F(1, (height+1)**(len(values)-i-1)) for i, v in enumerate(values)}
        rows.append({i: scale[g[j]] for i, g in enumerate(births)})
        scales.append(scale)
    model = Solid(len(births), tuple(rows))
    costs = {g: model.limits(fixed+[height*s[v] for v, s in zip(g, scales, strict=True)])
             for g in levels}
    return model, costs


def diagram(data, compact=False):
    """All finite input diagrams from filtration.py. Return the actual chain labels too."""
    levels, _ = parse(data, allow_empty=True)
    if not any(levels.values()):
        model, caps = graded(data)
        return model, caps, ()
    board = compile_board(data)
    nodes = board['controls']
    heights = [1]*len(nodes)
    for i, j in sorted(board['allowed_pairs']):
        heights[j] = max(heights[j], heights[i]+1)
    h = max(heights)
    if compact:
        labels = tuple((i,) for i in range(len(nodes)))
        rows = flag_rows(board)
    else:
        labels = tuple(chains(board, tuple(map(max, zip(*levels)))))
        rows = colored_rows(labels, heights)
    births = [nodes[s[-1]]['grade'] for s in labels]
    model, caps = with_grades(rows, births, levels, h)
    return model, caps, labels


def stabilize(model, budgets):
    """Rehouse any rational weighted-slot program and move caps off the decision grid."""
    rows = [tuple(F(model.gain(i, row)) for i in range(model.n)) for row in model.groups]
    stable = Stable(rows)
    baseline = model.limits([0]*len(rows))[2:]
    all_b = {g: [F(v-a, 2) for v, a in zip(caps[2:], baseline, strict=True)]
             for g, caps in budgets.items()}
    den = [lcm(*(x.denominator for x in row), *(b[j].denominator for b in all_b.values()))
           for j, row in enumerate(rows)]
    radius = (F(1, 2),)+tuple(F(1, d) for d in den)
    costs = {g: stable.caps(F(1, 2), [v+F(1, 2*d) for v, d in zip(b, den, strict=True)])
             for g, b in all_b.items()}
    return stable, costs, radius


def static(facets, *, grouped=False, linear=False):
    """One complex from its maximal faces. Choose fewer rows or small denominators."""
    if grouped and linear:
        raise ValueError('Choose either grouped or linear comparisons')
    base = sorted(faces(facets), key=lambda s: (len(s), s))
    if not base:
        model = Solid(1, ((0,),))
        return model, model.limits([0]), ()
    board = {'controls': [{'grade': (0,)} for _ in base],
             'allowed_pairs': [(i, j) for i, j in combinations(range(len(base)), 2)
                               if set(base[i]) < set(base[j])]}
    labels = tuple(chains(board, (0,)))
    make_rows = linear_rows if linear else grouped_rows if grouped else colored_rows
    rows = make_rows(labels, list(map(len, base)))
    model = Solid(len(labels), tuple(rows))
    return model, model.limits([1]*len(rows)), labels


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--turns')
    parser.add_argument('--complete', type=int)
    args = parser.parse_args()
    if args.complete:
        model, limit, _ = static(combinations(range(args.complete), 2))
        print('complete graph', args.complete, 'stages', model.n,
              'permanent limits', len(model.groups)+2)
        stable, caps, radius = stabilize(model, {(): limit})
        print('stable limits', len(caps[()]), 'error strictly below', min(radius),
              'convex cells', sum(1 for _ in stable.cells()))
    else:
        data = turns(args.turns) if args.turns else square()
        for compact in (True, False):
            model, costs, _ = diagram(data, compact)
            print('direct' if compact else 'subdivided', 'stages', model.n,
                  'permanent limits', len(model.groups)+2-len(next(iter(costs))),
                  'grade coordinates', len(next(iter(costs))))
