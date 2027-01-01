"""Four orders on the top two ranks of a double subdivision."""
from fractions import Fraction as F
from itertools import combinations

if __package__:
    from .incidence_limits import Solid, edge_rows, faces, static
else:
    from incidence_limits import Solid, edge_rows, faces, static


def top_rows(base, labels, h, *, separate):
    """Every full flag is a word in the order its original vertices appear."""
    halves = [[], []]
    stars = {s: [] for s in labels if len(s) == h-1}
    for i, flag in enumerate(labels):
        if len(flag) != h:
            continue
        seen, word = set(), []
        for v in flag:
            x, = set(base[v])-seen
            word.append(x)
            seen.add(x)
        parity = sum(x > y for x, y in combinations(word, 2)) % 2
        halves[parity].append((tuple(word), i))
        for sub in combinations(flag, h-1):
            stars[sub].append(i)
    assert len(halves[0]) == len(halves[1]) > 0
    m = len(halves[0])
    den = m if separate else 2*m+1
    for half in halves:
        for reverse in (False, True):
            scores = {i: j for j, (_, i) in enumerate(sorted(half, reverse=reverse), 1)}
            # Shift one side above half unless the previous rows already do so.
            offset = 0 if separate or reverse else m+1
            row = {}
            for i, flag in enumerate(labels):
                if len(flag) == h:
                    w = offset+scores.get(i, 0)
                elif len(flag) == h-1:
                    best = max((scores.get(t, 0) for t in stars[flag]), default=0)
                    w = den-offset-best
                else:
                    continue
                if w:
                    row[i] = F(w, den)
            yield row


def singleton_rows(base, labels):
    """Share a triple test with edge tests only on edges missing its top color."""
    colors = list(map(len, base))
    yield from edge_rows(labels, colors)[:2]
    for a in (1, 2, 3):
        palette = [i for i, c in enumerate(colors) if c == a]
        size = len(palette)
        for reverse, b in enumerate(c for c in (1, 2, 3) if c != a):
            order = palette[::-1] if reverse else palette
            high = {v: j for j, v in enumerate(order, 1)}
            other = [i for i, c in enumerate(colors) if c == b]
            mid = {v: j*(size+1) for j, v in enumerate(other, 1)}
            slack = len(other)*(size+1)+size
            den = 2*slack+1
            row = {}
            for i, s in enumerate(labels):
                t = sum(high.get(v, 0) for v in s)
                q = sum(mid.get(v, 0) for v in s)
                if len(s) == 3:
                    row[i] = F(t, den)
                elif len(s) == 2 and not t:
                    row[i] = F(q, den)
                elif len(s) == 1:
                    residual = t if t else q+size if q else slack
                    row[i] = F(den-residual, den)
            yield row


def layers(facets, *, separate=False, quadratic=False):
    """Return exact support rows and labels. Separate pairs are tested for h=3."""
    facets = tuple(facets)
    base = sorted(faces(facets), key=lambda s: (len(s), s))
    h = max(map(len, base), default=0)
    if (separate or quadratic) and (h != 3 or separate and quadratic):
        raise ValueError('Choose at most one special comparison, in dimension two')
    # Generate the labels without ever constructing exponential scores when
    # using either of the two bounded-precision options.
    bounded = separate or quadratic
    model, cap, labels = static(facets, grouped=not bounded, linear=bounded)
    if h < 2:
        return model, cap, labels
    rows = [r for r in model.groups if any(len(labels[i]) < h-1 and w for i, w in r.items())]
    if quadratic:
        rows = list(singleton_rows(base, labels))
    if separate:
        # Reassign the fixed part of one singleton row to each higher rank.
        # Two members of that higher rank now fail that row by themselves.
        for q in (2, 3):
            index = next(j for j, r in enumerate(rows)
                         if any(len(labels[i]) == q and w for i, w in r.items()))
            row = rows[index]
            shift = min(row[i] for i, s in enumerate(labels) if len(s) == 1)
            assert shift > F(1, 2)
            shifted = {i: row.get(i, 0)+(shift if len(s) == q else -shift)
                       for i, s in enumerate(labels) if len(s) in (1, q)}
            rows[index] = {i: w for i, w in shifted.items() if w}
    rows.extend(top_rows(base, labels, h, separate=separate))
    model = Solid(len(labels), tuple(rows))
    return model, model.limits([1]*len(rows)), labels
