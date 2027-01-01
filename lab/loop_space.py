"""Generator loops and relator discs in a stable 3D path experiment."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise

if __package__:
    from .filtration import below
    from .universal_layers import layers
    from .incidence_limits import stabilize, static, with_grades
else:
    from filtration import below
    from universal_layers import layers
    from incidence_limits import stabilize, static, with_grades


def walk(count, word):
    """Each nonzero signed generator traverses an oriented three-edge petal."""
    result = [0]
    for x in word:
        if type(x) is not int or not 1 <= abs(x) <= count:
            raise ValueError('Use signed generator numbers from one through the generator count')
        j = 2*abs(x)
        result.extend((j-1, j, 0) if x > 0 else (j, j-1, 0))
    return result


def attach(births, relations, base=()):
    """Map every simplex of a presentation complex to its earliest grade."""
    grades = {(0,): base}
    for i, g in enumerate(births, 1):
        for v in (2*i-1, 2*i):
            grades[v,] = g
        for a, b in pairwise(walk(len(births), [i])):
            grades[tuple(sorted((a, b)))] = g
    nxt = 1+2*len(births)
    for g, word in relations:
        path = walk(len(births), word)
        if not all(below(births[abs(x)-1], g) for x in word):
            raise ValueError('Relation precedes a generator appearing in its word')
        if len(path) == 1:
            continue
        hub, ring = nxt, list(range(nxt+1, nxt+len(path)))
        nxt += len(path)
        for (a, b), (u, v) in zip(pairwise(path), pairwise(ring+ring[:1]), strict=True):
            for tri in ((a, b, u), (b, u, v), (u, v, hub)):
                for k in (1, 2, 3):
                    for s in combinations(sorted(tri), k):
                        if s in grades and not below(grades[s], g):
                            raise ValueError('Inconsistent simplex grade')
                        grades.setdefault(s, g)
    return grades


@dataclass
class Experiment:
    count: int
    grades: dict
    model: object
    caps: dict
    radius: tuple
    paths: dict

    def loop(self, word):
        """Return a cyclic edge record in the final subdivision, including the last vertex."""
        answer = [self.paths[0, 0][0]]
        for edge in pairwise(walk(self.count, word)):
            answer.extend(self.paths[edge][1:])
        return answer

    def sample(self, edge, fraction, clearance=0):
        """A timed trajectory at one parameter of the edge family."""
        if not 0 <= fraction <= 1 or any(i not in range(self.model.n) for i in edge):
            raise ValueError('Invalid stage edge or sample parameter')
        u = [F(0)]*self.model.n
        a, b = edge
        u[a] += 1-F(fraction)
        u[b] += F(fraction)
        return self.model.canonical(u, clearance)


def realize(births, relations, queries, *, grouped=False, linear=False, strategy=None):
    """One marked loop per generator. Grouping saves readings at finer precision."""
    births = tuple(map(tuple, births))
    relations = [(tuple(g), tuple(w)) for g, w in relations]
    queries = tuple(dict.fromkeys(map(tuple, queries)))
    if not queries:
        raise ValueError('Need at least one grade')
    r = len(queries[0])
    all_levels = tuple(sorted(set((*queries, *births, *(g for g, _ in relations), (0,)*r))))
    if any(len(g) != r or any(type(v) is not int or v < 0 for v in g) for g in all_levels):
        raise ValueError('All grades must have the same number of nonnegative coordinates')
    grades = attach(births, relations, (0,)*r)
    base = sorted(grades, key=lambda s: (len(s), s))
    if strategy is None:
        board, costs, nodes = static(base, grouped=grouped, linear=linear)
    else:
        if grouped or linear or strategy not in ('compact', 'quadratic', 'separate'):
            raise ValueError('Choose one comparison strategy')
        # Without any 2-cells the low-dimensional construction already suffices.
        full = any(len(s) == 3 for s in base)
        board, costs, nodes = layers(base, quadratic=full and strategy == 'quadratic',
                                     separate=full and strategy == 'separate')
    if r:
        stamps = [grades[base[s[-1]]] for s in nodes]
        board, budgets = with_grades(board.groups, stamps, all_levels, max(map(len, base)))
    else:
        budgets = {(): costs}
    stable, limits, radius = stabilize(board, budgets)
    node = {s: i for i, s in enumerate(nodes)}
    idx = {s: i for i, s in enumerate(base)}
    paths = {(0, 0): (node[idx[0,],],)}
    for edge, j in idx.items():
        if len(edge) == 2:
            x, y = (idx[v,] for v in edge)
            chain = (node[x,], node[x, j], node[j,], node[y, j], node[y,])
            paths[edge] = chain
            paths[edge[::-1]] = chain[::-1]
    return Experiment(len(births), grades, stable, {g: limits[g] for g in queries}, radius, paths)


def presentation(count, relators, *, grouped=False, linear=False, strategy=None):
    """Ungraded experiment with optional grouping of higher ranks."""
    if type(count) is not int or count < 0:
        raise ValueError('Use a nonnegative generator count')
    return realize([()]*count, [((), w) for w in relators], [()],
                   grouped=grouped, linear=linear, strategy=strategy)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('generators', type=int)
    parser.add_argument('--relation', nargs='+', type=int, action='append', default=[])
    parser.add_argument('--word', nargs='*', type=int, default=[])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--strategy', choices=('compact', 'quadratic', 'separate'),
                      help='flag orders with 11, 13 or 15 readings on two-dimensional inputs')
    mode.add_argument('--linear', action='store_true',
                      help='use incidence tests with linear denominators')
    mode.add_argument('--grouped', action='store_true',
                        help='combine incidence tests at the cost of finer travel limits')
    args = parser.parse_args()
    kit = presentation(args.generators, args.relation, grouped=args.grouped, linear=args.linear,
                       strategy=args.strategy)
    print('stages', kit.model.n, 'readings', len(kit.radius), 'error below', min(kit.radius))
    print('loop legs', len(kit.loop(args.word))-1)
    print('stages along loop', *kit.loop(args.word))
