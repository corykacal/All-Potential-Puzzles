"""Products with coordinate projections. See research/universal/universal_panel.md."""
from dataclasses import dataclass
from itertools import combinations

if __package__:
    from .group_axes import Kit, presentation_cells
    from .incidence_limits import with_grades, stabilize
else:
    from group_axes import Kit, presentation_cells
    from incidence_limits import with_grades, stabilize


def levels(settings):
    settings = tuple(sorted(set(map(tuple, settings))))
    if not settings:
        raise ValueError("Need a nonempty panel")
    r = len(settings[0])
    if any(len(q) != r or any(type(a) is not int or a < 0 for a in q) for q in settings):
        raise ValueError("Expected nonnegative integer tuples of the same length")
    return settings


def graded(n, relations, settings, *, linear=False):
    """All generators available throughout. Disks appear at specified births."""
    relations = [(tuple(q), tuple(w)) for q, w in relations]
    relations = [(q, w) for q, w in relations if w]
    settings = levels(settings)
    zero = (0,)*len(settings[0])
    births = [q for q, _ in relations]
    stamps = levels([zero, *settings, *births])
    gen, ends, faces, board, patches = presentation_cells(
        n, [w for _, w in relations], linear=linear)
    grades = [zero]*board.n
    for q, patch in zip(births, patches, strict=True):
        for cell in patch:
            grades[cell] = q
    board, limits = with_grades(board.groups, grades, stamps, 3)
    model, caps, radii = stabilize(board, limits)
    return {q: Kit(gen, ends, faces, model, caps[q], radii) for q in settings}


@dataclass
class Panel:
    size: int
    settings: tuple
    relations: tuple
    kits: dict

    def encode(self, marking):
        """Pack a dictionary of factor words into one common word."""
        if set(marking) - set(self.settings):
            raise ValueError("Unknown setting")
        word = []
        for i, q in enumerate(self.settings):
            for x in marking.get(q, ()):
                if type(x) is not int or not 1 <= abs(x) <= self.size:
                    raise ValueError("Unknown factor generator")
                word.append(x + (1 if x > 0 else -1)*i*self.size)
        return tuple(word)


def universal_ranks(requests, positions=None):
    """Minimum scalar settings preserving every diagram as embedded subgroups.

    Input rows are distinct grade tuples specifying a finite subposet.
    Output rows follow input order. Return None if impossible at this resolution.
    """
    from itertools import product

    points = tuple(map(tuple, requests))
    if len(levels(points)) != len(points):
        raise ValueError("Give each request one distinct input tuple")
    if positions is not None and (type(positions) is not int or positions < 1):
        raise ValueError("Use a positive number of positions")
    n = len(points)
    required = {(i, j) for i, x in enumerate(points) for j, y in enumerate(points)
                if all(a <= b for a, b in zip(x, y))}
    missing = frozenset((x, y) for x in range(n) for y in range(n)
                        if (x, y) not in required and any(
                            (z, x) in required and (z, y) in required for z in range(n)))
    if not missing:
        return ((),)*n
    axes = {}
    for t in product(range(min(n, positions or n)), repeat=n):
        if len(set(t)) != max(t)+1 or any(t[i] > t[j] for i, j in required):
            continue
        removed = frozenset((i, j) for i, j in missing if t[i] > t[j])
        if removed:
            axes.setdefault(removed, t)
    pending = [(missing, ((),)*n)]
    seen = {missing}
    for need, q in pending:
        for covered, t in axes.items():
            left = need-covered
            if left in seen:
                continue
            more = tuple(row+(v,) for row, v in zip(q, t))
            if not left:
                return more
            seen.add(left)
            pending.append((left, more))
    return None


def projection_panel(n, relators, settings, *, linear=False):
    """Compile products of a chosen presented group, forgetting coordinates."""
    if type(n) is not int or n < 1:
        raise ValueError("Need a positive alphabet size")
    settings = levels(settings)
    relators = [tuple(w) for w in relators]
    zero = (0,)*len(settings[0])
    result = Panel(n, settings, (), {})
    relations = []
    for i, q in enumerate(settings):
        for w in relators:
            if w:
                relations.append((zero, result.encode({q: w})))
        for axis, price in enumerate(q):
            later = [p[axis] for p in settings if p[axis] > price]
            if later:
                birth = list(zero)
                birth[axis] = min(later)
                for x in range(i*n+1, (i+1)*n+1):
                    relations.append((tuple(birth), (x,)))
    for a, b in combinations(range(1, n*len(settings)+1), 2):
        if (a-1)//n != (b-1)//n:
            relations.append((zero, (a, b, -a, -b)))
    result.relations = tuple(relations)
    result.kits = graded(n*len(settings), relations, settings, linear=linear)
    return result
