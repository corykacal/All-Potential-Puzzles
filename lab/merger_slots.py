"""Compress monotone networks into one stable projected housing."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations

if __package__:
    from .flat_orders import direct_orders, forest_orders, flats, embeds
    from .filtration import below, parse
    from .incidence_limits import diagram, stabilize, static, with_grades
    from .test_stable_diagrams import Stable
else:
    from flat_orders import direct_orders, forest_orders, flats, embeds
    from filtration import below, parse
    from incidence_limits import diagram, stabilize, static, with_grades
    from test_stable_diagrams import Stable


@dataclass
class Network:
    n: int
    links: tuple
    model: Stable
    caps: dict
    scale: int

    def path(self, i):
        """In order from lower to higher endpoint. The third segment is switched."""
        a, b, _ = self.links[i]
        foot = self.n+len(self.links)+2*i
        return a, foot, self.n+i, foot+1, b

    def target(self, grade):
        edges = []
        for i, (_, _, birth) in enumerate(self.links):
            path = self.path(i)
            for j, (a, b) in enumerate(zip(path, path[1:])):
                if j != 2 or below(birth, grade):
                    edges.append(tuple(sorted((a, b))))
        return set(edges)


def network(n, links, queries):
    """links = triples (station, station, tuple birth grade). Parallel links are legal."""
    links = tuple((min(a, b), max(a, b), tuple(g)) for a, b, g in links)
    queries = tuple(dict.fromkeys(map(tuple, queries)))
    if type(n) is not int or n < 1 or not queries or not queries[0]:
        raise ValueError('Need stations and a nonempty list of nonempty tuple grades')
    if any(type(a) is not int or type(b) is not int or not 0 <= a < b < n for a, b, _ in links):
        raise ValueError('Use two distinct existing stations')
    dims = len(queries[0])
    grades = queries+tuple(g for _, _, g in links)
    if any(len(g) != dims or any(type(x) is not int or x < 0 for x in g) for g in grades):
        raise ValueError('Use nonnegative integer grades of equal length')
    ranks = [{v: i+1 for i, v in enumerate(sorted(set(col)))} for col in zip(*grades)]
    top = max(map(len, ranks))
    gap = top+1
    m = len(links)
    size = n+m
    scale = 4*(size+1)*gap
    vertices = list(range(n))
    hubs = list(range(n, size))
    # Low to high charges. Every variable order places each hub above both endpoints.
    blocks = [[] for _ in vertices]
    for i, (_, b, _) in enumerate(links):
        blocks[b].append(n+i)
    mixed = [x for v in reversed(vertices) for x in [v]+blocks[v]]
    orders = [hubs+vertices, mixed, vertices+hubs, vertices+hubs[::-1]]
    orders += [vertices+hubs]*(dims-3)
    rows = []
    for j, order in enumerate(orders):
        base = scale//2 if j == 0 else 0
        w = [0]*size
        for i, v in enumerate(order, 1):
            w[v] = base+i*gap
        for i, (a, b, birth) in enumerate(links):
            for v in (a, b):
                tag = ranks[j-1][birth[j-1]] if v == b and 1 <= j <= dims else 0
                w.append(scale-max(w[n+i], w[v])-top+tag)
        rows.append([F(v, scale) for v in w])
    model = Stable(rows)
    caps = {}
    for g in queries:
        scores = [top]+[ranks[j][g[j]] for j in range(dims)]+[top]*(3-dims)
        allowances = [F(2*(scale-top+t)+1, 2*scale) for t in scores]
        caps[g] = model.caps(F(1, 2), allowances)
    return Network(n, links, model, caps, scale)


def flat_network(n, vectors, orders=None):
    """Use a graph flat embedding to choose exactly the necessary connections."""
    items = sorted(set(vectors))
    if not items or any(type(v) is not int or v <= 0 or v.bit_count() != 2
                        or v >= 1 << n for v in items):
        raise ValueError('Use nonempty two-bit masks')
    if orders is None:
        orders = forest_orders(items) or direct_orders(items)
    if not embeds(items, orders):
        raise ValueError('These orders miss a required separation')
    costs = {v: tuple(len(r)-r.index(v) for r in orders) for v in items}
    queries = [tuple(max((costs[v][i] for v in x), default=0) for i in range(len(orders)))
               for x in sorted(flats(items), key=lambda s: (len(s), sorted(s)))]
    links = [(*[i for i in range(n) if v >> i & 1], costs[v]) for v in items]
    return network(n, links, queries)


def components_diagram(data):
    """Realize finite sets and their maps on components. Vertices can be born late."""
    levels, arrows = parse(data, allow_empty=True)
    if any(len(f) > 1 for faces in levels.values() for f in faces):
        raise ValueError('Use discrete levels for the component comparison')
    ids = {(g, v): i for i, (g, v) in enumerate((g, v) for g in sorted(levels)
                                                for v in range(len(levels[g])))}
    if not ids:
        model, budgets, _ = diagram(data)
        stable, caps, radius = stabilize(model, budgets)
        return stable, caps, radius, {}
    birth = {(i,): g for (g, v), i in ids.items()}
    for (g, h), image in arrows.items():
        if g == h or any(g != t != h and below(g, t) and below(t, h) for t in levels):
            continue
        for v, w in enumerate(image):
            birth[ids[g, v], ids[h, w]] = h
    base = sorted(birth, key=lambda s: (len(s), s))
    model, _, labels = static(base)
    births = [birth[base[s[-1]]] for s in labels]
    size = max(map(len, base))
    housing, costs = with_grades(model.groups, births, levels, size)
    stable, caps, radius = stabilize(housing, costs)
    # Each original station survives as a vertex after both subdivisions.
    marks = {s[0]: i for i, s in enumerate(labels) if len(s) == 1 and s[0] < len(ids)}
    return stable, caps, radius, {key: marks[i] for key, i in ids.items()}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('stations', type=int)
    parser.add_argument('edges', type=int, nargs='+', help='one two-bit mask for each edge')
    args = parser.parse_args()
    kit = flat_network(args.stations, args.edges)
    dims = len(next(iter(kit.caps)))
    print('stages', kit.model.n, 'settings', len(kit.caps), 'adjustable', dims,
          'fixed', len(kit.model.rows)+1-dims)
    print('error strictly below', F(1, kit.scale), 'cells', sum(1 for _ in kit.model.cells()))
    print('first setting', *next(iter(kit.caps.values())))
