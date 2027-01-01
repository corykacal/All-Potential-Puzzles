"""Find the fewest adjustable readings realizing whole diagrams of sets or binary maps."""
from dataclasses import dataclass
from itertools import product

if __package__:
    from .merger_slots import components_diagram
    from .loop_space import realize
else:
    from merger_slots import components_diagram
    from loop_space import realize


@dataclass
class Record:
    kind: str
    sizes: tuple
    maps: dict


@dataclass
class Program:
    grades: tuple
    records: tuple

    @property
    def count(self):
        return len(self.grades[0])


def evaluate(kind, arrow, x):
    if kind != 'binary':
        return arrow[x]
    y = 0
    while x:
        bit = x & -x
        y ^= arrow[bit.bit_length()-1]
        x -= bit
    return y


def complete(kind, sizes, arrows):
    """Insert identities and compositions. Return None for inconsistent maps."""
    f = dict(arrows)
    for i, d in enumerate(sizes):
        identity = tuple(1 << j if kind == 'binary' else j for j in range(d))
        if f.setdefault((i, i), identity) != identity:
            return None
    while True:
        n = len(f)
        for (a, b), u in list(f.items()):
            for (c, d), v in list(f.items()):
                if b == c:
                    w = tuple(evaluate(kind, v, x) for x in u)
                    if f.setdefault((a, d), w) != w:
                        return None
        if len(f) == n:
            return Record(kind, sizes, f)


def size(kind, d):
    return 1 << d if kind == 'binary' else d


def diagram(kind, sizes, arrows):
    sizes = tuple(sizes)
    if kind not in ('set', 'pointed', 'binary') or not sizes:
        raise ValueError('Use one or more set, pointed or binary observations')
    if any(type(d) is not int or d < int(kind == 'pointed') for d in sizes):
        raise ValueError('Use valid finite sizes')
    maps = {key: tuple(y) for key, y in arrows.items()}
    for (i, j), y in maps.items():
        if (i not in range(len(sizes)) or j not in range(len(sizes)) or len(y) != sizes[i]
                or (kind == 'pointed' and y[0] != 0)
                or any(type(x) is not int or not 0 <= x < size(kind, sizes[j]) for x in y)):
            raise ValueError('Invalid arrow')
    record = complete(kind, sizes, maps)
    if record is None:
        raise ValueError('Supplied arrows do not commute')
    return record


def extend(record, comparisons):
    """Search over missing maps with automatic path equality checks."""
    kind, sizes, arrows = record.kind, record.sizes, record.maps
    if not arrows.keys() <= comparisons:
        return None
    pending = comparisons-arrows.keys()
    if not pending:
        return record
    if any((j, i) in comparisons and sizes[j] != sizes[i] for i, j in pending):
        return None
    base = int(kind == 'pointed')
    i, j = min(pending, key=lambda e: (size(kind, sizes[e[1]])**(sizes[e[0]]-base), e))
    for tail in product(range(size(kind, sizes[j])), repeat=sizes[i]-base):
        trial = complete(kind, sizes, {**arrows, (i, j): (0,)*base+tail})
        if trial:
            done = extend(trial, comparisons)
            if done:
                return done
    return None


def relation(grades):
    return frozenset((i, j) for i, x in enumerate(grades) for j, y in enumerate(grades)
                     if all(a <= b for a, b in zip(x, y, strict=True)))



def minimum(*records, positions=None):
    """Minimum shared controls. Separate housings, same requested comparisons."""
    if not records or any(r.maps.keys() != records[0].maps.keys() for r in records):
        raise ValueError('Need records of the same shape')
    if positions is not None and (type(positions) is not int or positions <= 0):
        raise ValueError('Use a positive position count')
    n = len(records[0].sizes)
    k = min(positions or n, n)
    start = ((),)*n
    pending = [(start, relation(start))]
    seen = {pending[0][1]}
    axes = None
    for grades, pairs in pending:
        expanded = tuple(extend(r, pairs) for r in records)
        if all(expanded):
            return Program(grades, expanded)
        if axes is None:
            axes = []
            for x in product(range(k), repeat=n):
                if len(set(x)) == max(x)+1 and all(x[i] <= x[j] for i, j in records[0].maps):
                    axis = tuple((a,) for a in x)
                    axes.append((axis, relation(axis)))
        for axis, order in axes:
            smaller = pairs & order
            if smaller not in seen:
                seen.add(smaller)
                pending.append((tuple(a+b for a, b in zip(grades, axis)), smaller))
    return None


def housing(program, index=0):
    """Return stable model, queried caps, radii and component marks or generator IDs."""
    r = program.records[index]
    gs = program.grades
    reps = tuple(dict(zip(gs, range(len(gs)))).values())
    edges = [(i, j) for i in reps for j in reps if i != j and (i, j) in r.maps
             and not any(k != i and k != j and (i, k) in r.maps and (k, j) in r.maps
                         for k in reps)]
    if r.kind == 'binary':
        births, ids, rels = [], {}, []
        for i in reps:
            for v in range(r.sizes[i]):
                births.append(gs[i])
                ids[gs[i], v] = len(births)
        for i, j in edges:
            for v, image in enumerate(r.maps[i, j]):
                inv = [-ids[gs[j], k] for k in range(r.sizes[j]) if image >> k & 1]
                rels.append((gs[j], [ids[gs[i], v]]+inv))
        kit = realize(births, rels, gs)
        return kit.model, kit.caps, kit.radius, ids
    # A single constant column handles the backend's positive arity requirement.
    grades = {i: gs[i] or (0,) for i in reps}
    levels = [(grades[i], [[x] for x in range(r.sizes[i])]) for i in reps]
    arrows = [(grades[i], grades[j], r.maps[i, j]) for i, j in edges]
    if r.kind == 'pointed' and program.count:
        origin = (0,)*program.count
        if origin not in gs:
            levels.append((origin, [[0]]))
            arrows.extend((origin, grades[j], (0,)) for j in reps
                          if not any(v == j for u, v in edges))
    model, caps, radius, marks = components_diagram({'levels': levels, 'arrows': arrows})
    selected = {g: caps[g or (0,)] for g in gs}
    labels = {(g if program.count else (), v): i for (g, v), i in marks.items()}
    return model, selected, radius, labels
