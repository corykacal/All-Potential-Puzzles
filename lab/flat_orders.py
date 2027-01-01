"""Check order dimension via binary flats or via laminar supports."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, permutations


def coordinates(vectors):
    """Span as a map from binary vectors to one representation in this list."""
    known = {0: 0}
    for i, v in enumerate(vectors):
        if type(v) is not int or v <= 0:
            raise ValueError("Use positive integer masks")
        if v not in known:
            known.update({x ^ v: y | (1 << i) for x, y in known.items()})
    return known


def basis_orders(vectors):
    """Find rank-many orders using the laminar support criterion, if possible."""
    items = tuple(sorted(set(vectors)))
    if not items:
        raise ValueError("Need a nonempty configuration")
    d = len(coordinates(items)).bit_length()-1
    if len(items) > 2*d-1:
        return None
    for basis in combinations(items, d):
        c = coordinates(basis)
        if len(c) != 1 << d:
            continue
        if any(c[x] & c[y] not in (0, c[x], c[y]) for x, y in combinations(items, 2)):
            continue
        return tuple(tuple(sorted(items, key=lambda v: (not c[v] & (1 << i), c[v].bit_count())))
                     for i in range(d))
    return None


def _reduce(v, pivots):
    """Reduce v against echelon rows. Keep the actual expression as a bitmask."""
    mask = 0
    while v:
        if v.bit_length() not in pivots:
            break
        w, ids = pivots[v.bit_length()]
        v, mask = v ^ w, mask ^ ids
    return v, mask


def _pivots(vectors):
    pivots = {}
    for i, v in enumerate(vectors):
        if type(v) is not int or v <= 0:
            raise ValueError("Use positive integer masks")
        rem, mask = _reduce(v, pivots)
        if rem:
            pivots[rem.bit_length()] = rem, mask ^ (1 << i)
    return pivots


def _support(mask, items):
    return frozenset(v for j, v in enumerate(items) if mask >> j & 1)


def forest_basis(vectors):
    """Polynomial recognition by splitting fundamental circuits into a forest."""
    items = tuple(sorted(set(vectors)))
    if not items:
        raise ValueError("Need a nonempty configuration")
    pivots = _pivots(items)
    d = len(pivots)
    if len(items) > 2*d-1:
        return None
    work = []
    for v in items:
        members = _support(_reduce(v, pivots)[1], items)
        if members != {v}:
            work.append(members | {v})
    leaves = set()
    while work:
        circuit = work.pop()
        cols = sorted(circuit)[1:]
        span = _pivots(cols)
        for v in items:
            if v in circuit:
                continue
            rem, mask = _reduce(v, span)
            if rem == 0:
                side = _support(mask, cols)
                work.extend((side | {v}, (circuit-side) | {v}))
                break
        else:
            leaves.add(circuit)
    if len(leaves) != len(items)-d:
        return None

    where = {v: [] for v in items}
    for i, c in enumerate(leaves):
        for v in c:
            where[v].append(i)
    parent = list(range(len(leaves)))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    omit = set()
    for v, uses in where.items():
        if len(uses) > 2:
            return None
        if len(uses) == 2:
            a, b = map(root, uses)
            if a == b:
                return None
            parent[a] = b
            omit.add(v)
    # Choose the circuit containing the first private element in each component
    # as its root. All shared elements point to subtrees away from that root.
    rooted = set()
    for v, uses in where.items():
        if len(uses) == 1:
            component = root(uses[0])
            if component not in rooted:
                omit.add(v)
                rooted.add(component)
    basis = tuple(v for v in items if v not in omit)
    assert len(basis) == len(_pivots(basis)) == d
    return basis


def polygon(vectors):
    """Return endpoints of noncrossing chords realizing the input dependencies."""
    items = tuple(sorted(set(vectors)))
    basis = forest_basis(items)
    if basis is None:
        return None
    pivots = _pivots(basis)
    supports = {v: _reduce(v, pivots)[1] for v in items}
    # Sort by membership in larger sets first. Each nested set is an interval.
    masks = sorted(supports.values(), key=lambda s: (-s.bit_count(), s))
    order = sorted(range(len(basis)), key=lambda i: tuple(1-(s >> i & 1) for s in masks))
    edges = {}
    for v, mask in supports.items():
        slots = [j for j, i in enumerate(order) if mask >> i & 1]
        assert len(slots) == slots[-1]-slots[0]+1
        edges[v] = (slots[0], slots[-1]+1)
    return edges


def forest_orders(vectors):
    edges = polygon(vectors)
    if edges is None:
        return None
    d = max(y for x, y in edges.values())

    def priority(i, v):
        a, b = edges[v]
        return not a <= i < b, b-a, v
    return tuple(tuple(sorted(edges, key=lambda v: priority(i, v))) for i in range(d))


def flats(vectors):
    """Generate all realized closed sets by repeatedly adjoining one vector."""
    items = frozenset(vectors)
    result = {frozenset()}
    pending = list(result)
    while pending:
        flat = pending.pop()
        for v in items-flat:
            larger = items.intersection(coordinates((*flat, v)))
            if larger not in result:
                result.add(larger)
                pending.append(larger)
    return result


def embeds(vectors, orders):
    ranks = [{v: len(row)-i for i, v in enumerate(row)} for row in orders]
    if any(set(row) != set(vectors) or len(row) != len(set(row)) for row in orders):
        return False
    levels = {x: tuple(max((rank[v] for v in x), default=0) for rank in ranks)
              for x in flats(vectors)}
    return all((x <= y) == all(a <= b for a, b in zip(u, w))
               for x, u in levels.items() for y, w in levels.items())


def direct_orders(vectors):
    """Exact order search via all permutations. Factorial, intended through 7 vectors."""
    items = tuple(sorted(set(vectors)))
    if not items:
        raise ValueError("Need a nonempty configuration")
    closed = flats(items)
    # Only maximal flats omitting v need witnessing. An order separating
    # a larger flat from v also separates every subset.
    tests = [(v, x) for x in closed for v in items if v not in x
             and not any(x < y and v not in y for y in closed)]
    witnesses = {}
    for row in permutations(items):
        index = {v: i for i, v in enumerate(row)}
        mask = sum(1 << t for t, (v, x) in enumerate(tests)
                   if all(index[v] < index[u] for u in x))
        witnesses.setdefault(mask, row)
    maximal = []
    for m in sorted(witnesses, key=int.bit_count, reverse=True):
        if not any(m & b == m for b in maximal):
            maximal.append(m)
    choices = [tuple(m for m in maximal if m >> i & 1) for i in range(len(tests))]

    @lru_cache(maxsize=4096)
    def solve(left, budget):
        if not left:
            return ()
        if budget == 0 or max((m & left).bit_count() for m in maximal)*budget < left.bit_count():
            return None
        options = min((c for i, c in enumerate(choices) if left >> i & 1), key=len)
        for test in sorted(options, key=lambda m: (left & m).bit_count(), reverse=True):
            rest = solve(left & ~test, budget-1)
            if rest is not None:
                return (witnesses[test],)+rest
        return None

    try:
        for size in range(1, len(items)+1):
            solution = solve((1 << len(tests))-1, size)
            if solution:
                return solution
        raise AssertionError("One order for each vector always suffices")
    finally:
        solve.cache_clear()


def mergers(n, vectors, orders):
    """Component-only diagram for graph edges given by two-bit masks."""
    items = tuple(sorted(set(vectors)))
    if n < 2 or not items or any(e.bit_count() != 2 or not 0 < e < 1 << n for e in items):
        raise ValueError("Specify graph edges by two-bit masks on the given vertices")
    if not embeds(items, orders):
        raise ValueError("The supplied orders miss a required separation")
    grades, labels = {}, {}
    levels, arrows = [], []
    for x in sorted(flats(items), key=lambda s: (len(s), sorted(s))):
        grades[x] = [max((len(r)-r.index(v) for v in x), default=0) for r in orders]
        label = list(range(n))
        for e in sorted(x):
            a, b = sorted(label[i] for i in range(n) if e >> i & 1)
            label = [a if i == b else i for i in label]
        parts = sorted(set(label))
        labels[x] = [parts.index(i) for i in label]
        levels.append([grades[x], [[i] for i in range(len(parts))]])
        for y in grades:
            if y < x:
                arrow = [labels[x][labels[y].index(i)] for i in range(max(labels[y])+1)]
                arrows.append([grades[y], grades[x], arrow])
    return {"levels": levels, "arrows": arrows}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("vectors", nargs="+", type=int)
    parser.add_argument("--direct", action="store_true", help="enumerate every order")
    parser.add_argument("--stations", type=int, help="compile edge masks into a merger diagram")
    args = parser.parse_args()
    print("rank", len(_pivots(args.vectors)))
    print("polygon", polygon(args.vectors))
    orders = forest_orders(args.vectors)
    print("basis orders", orders)
    if args.direct:
        orders = direct_orders(args.vectors)
        print("minimum orders", orders)
    if args.stations:
        if orders is None:
            parser.error("Rank is insufficient. For small inputs use --direct.")
        if __package__:
            from .face_meters import graded
        else:
            from face_meters import graded
        model, caps = graded(mergers(args.stations, args.vectors, orders))
        print("challenge settings", len(caps), "stages", model.n)
        print("permanent limits", len(model.groups)+2-len(orders), "adjustable limits", len(orders))
