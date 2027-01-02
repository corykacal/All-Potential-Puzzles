"""Puzzles around one shaft: a search by whole clicks, and the stops that threads add.

Parts turn about one axis and slide along it. N cells make a full turn. A part is a set of cells
(ring, turn, layer). Its place is (turn, rise). A thread climbs L layers in a full turn, so the
places (i, j) and (i + N, j - L) are the same. See research/universal/one_shaft.md.

    python -B lab/one_shaft.py          prints the tables of the note
"""
import itertools
from fractions import Fraction as F
from math import gcd

# ---------------------------------------------------------------- whole clicks


def home(N, L, x):
    """The standard name of a place, with the turn between 0 and N - 1."""
    return x[0] % N, x[1] + L * (x[0] // N)


def cells(N, L, part, place):
    return {(r, *home(N, L, (place[0] + i, place[1] + j))) for r, i, j in part}


def free(N, L, parts, places):
    used = [cells(N, L, a, x) for a, x in zip(parts, places)]
    return all(u.isdisjoint(v) for u, v in itertools.combinations(used, 2))


def search(N, L, parts, movers, start, single=False, limit=200000):
    """Every arrangement that clicks reach. One click turns or slides a group of the movers."""
    start = tuple(home(N, L, x) for x in start)
    if not free(N, L, parts, start):
        return set()
    groups = [[m] for m in movers] if single else [
        g for k in range(1, len(movers) + 1) for g in itertools.combinations(movers, k)]
    seen, todo = {start}, [start]
    while todo:
        a = todo.pop()
        for g in groups:
            for d in (1, 0), (-1, 0), (0, 1), (0, -1):
                b = list(a)
                for p in g:
                    b[p] = home(N, L, (a[p][0] + d[0], a[p][1] + d[1]))
                b = tuple(b)
                if b not in seen and free(N, L, parts, b):
                    seen.add(b)
                    todo.append(b)
                    if len(seen) > limit:
                        raise OverflowError("too many arrangements")
    return seen


def finer(H, parts):
    """The same parts with every cell cut into H by H."""
    return [{(r, H * i + a, H * j + b) for r, i, j in p for a in range(H) for b in range(H)}
            for p in parts]


def box(N, layers, rings):
    """A housing that closes the layers 0 to layers - 1 at both ends."""
    return {(r, i, j) for r in range(rings) for i in range(N) for j in (-1, layers)}


# ---------------------------------------------------------------- threads and level faces

FORMS = {"turn": (1, 0), "level": (0, 1), "thread": (-1, 1)}


def contact(n, p, q, form):
    """The row of a contact between two parts. The last part is the frame and stands still."""
    a, b = form
    row = [0] * (2 * n)
    row[2 * p] += a
    row[2 * p + 1] += b
    row[2 * q] -= a
    row[2 * q + 1] -= b
    return row[:-2]


def det(m):
    m, s, prev = [list(r) for r in m], 1, 1
    n = len(m)
    for k in range(n - 1):
        if m[k][k] == 0:
            for i in range(k + 1, n):
                if m[i][k]:
                    m[k], m[i], s = m[i], m[k], -s
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return s * m[-1][-1]


def reduce(rows):
    """Row reduction with fractions. Returns the rows and the pivot columns."""
    m, piv, r = [[F(x) for x in row] for row in rows], [], 0
    for c in range(len(m[0])):
        k = next((i for i in range(r, len(m)) if m[i][c]), None)
        if k is None:
            continue
        m[r], m[k] = m[k], m[r]
        m[r] = [x / m[r][c] for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                m[i] = [x - m[i][c] * y for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
        if r == len(m):
            break
    return m, piv


def inverse(m):
    n = len(m)
    rows, _ = reduce([list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(m)])
    return [r[n:] for r in rows]


def stop_sizes(n, leads):
    """Count the sets of contacts that hold n parts rigid, by the size of their determinant d.

    A stop of such a set has readings that are multiples of 1/d."""
    forms = [(1, 0)] + [(-a, 1) for a in leads]
    rows = [contact(n, p, q, f) for p, q in itertools.combinations(range(n), 2) for f in forms]
    count = {}
    for s in itertools.combinations(rows, 2 * (n - 1)):
        d = abs(det(s))
        count[d] = count.get(d, 0) + 1
    return dict(sorted(count.items()))


def move_kinds(n):
    """The directions of the straight moves between neighbouring stops, with a thread of one layer a
    click and level faces. In each of them all contacts but one of a rigid set stay as they are."""
    rows = [contact(n, p, q, f) for p, q in itertools.combinations(range(n), 2) for f in FORMS.values()]
    size, kinds = 2 * (n - 1), set()
    for s in itertools.combinations(rows, size - 1):
        v = [(-1) ** j * det([r[:j] + r[j + 1:] for r in s]) for j in range(size)]
        g = gcd(*v)
        if g:
            sign = 1 if next(x for x in v if x) > 0 else -1
            kinds.add(tuple(sign * x // g for x in v))
    return sorted(kinds)


def half_stops():
    """Every half stop of four parts with one thread of one layer a click and level faces.

    Returns (contacts, place, ways out) for each. The contact values run over 0 and 1, which covers
    all cases up to shifts by whole numbers."""
    n, out = 4, []
    names = [(p, q, f) for p, q in itertools.combinations(range(n), 2) for f in FORMS]
    for s in itertools.combinations(names, 6):
        m = [contact(n, p, q, FORMS[f]) for p, q, f in s]
        if abs(det(m)) != 2:
            continue
        inv = inverse(m)
        ways = [[inv[i][j] for i in range(6)] for j in range(6)]
        for k in itertools.product((0, 1), repeat=6):
            v = [sum(a * b for a, b in zip(r, k)) for r in inv]
            if any(x.denominator > 1 for x in v):
                out.append((s, v, ways))
    return out


def half_stop_is_simple(stop):
    """Each pair of parts has exactly one whole contact value, and each way out of the stop leads to
    a whole arrangement before it meets another contact."""
    s, v, ways = stop
    n = 4
    rows = {(p, q, f): contact(n, p, q, g) for p, q in itertools.combinations(range(n), 2)
            for f, g in FORMS.items()}
    value = {k: sum(a * b for a, b in zip(r, v)) for k, r in rows.items()}
    for p, q in itertools.combinations(range(n), 2):
        if sum(value[p, q, f].denominator == 1 for f in FORMS) != 1:
            return False
    for w in ways:
        for sign in (1, -1):
            if any((a + sign * b).denominator > 1 for a, b in zip(v, w)):
                return False
            for k, r in rows.items():
                speed = sign * sum(a * b for a, b in zip(r, w))
                x = value[k]
                if speed and x.denominator > 1:
                    nearest = (x.__floor__() + 1 - x) / speed if speed > 0 else (x - x.__floor__()) / -speed
                    if nearest < 1:
                        return False
    return True


def segment(n, p, q, a, b):
    """Equalities and inequalities that keep the place of p against q on the segment from a to b."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    along, across = contact(n, p, q, (dx, dy)), contact(n, p, q, (-dy, dx))
    return [(across, -dy * a[0] + dx * a[1])], [
        (along, dx * b[0] + dy * b[1]), ([-x for x in along], -dx * a[0] - dy * a[1])]


def stretch(size, equal, less):
    """The ends of a set of arrangements that is at most one line long. None if it is larger."""
    rows, piv = reduce([list(c) + [r] for c, r in equal])
    if size in piv:
        return []
    loose = [c for c in range(size) if c not in piv]
    base = [F(0)] * size
    for r, c in enumerate(piv):
        base[c] = rows[r][size]
    if len(loose) > 1:
        return None
    way = [F(0)] * size
    if loose:
        way[loose[0]] = F(1)
        for r, c in enumerate(piv):
            way[c] = -rows[r][loose[0]]
    lo = hi = None
    for c, r in less:
        a = sum(x * y for x, y in zip(c, way))
        b = r - sum(x * y for x, y in zip(c, base))
        if a == 0:
            if b < 0:
                return []
        elif a > 0:
            hi = b / a if hi is None else min(hi, b / a)
        else:
            lo = b / a if lo is None else max(lo, b / a)
    if not loose:
        return [tuple(base)]
    if lo is None or hi is None:
        return None
    if lo > hi:
        return []
    return sorted({tuple(b + t * w for b, w in zip(base, way)) for t in (lo, hi)})


def arrangements(n, slots):
    """All arrangements of n parts joined by pins in slots. A slot is a list of straight pieces."""
    out = set()
    for choice in itertools.product(*[pieces for _, _, pieces in slots]):
        equal, less = [], []
        for (p, q, _), (a, b) in zip(slots, choice):
            e, l = segment(n, p, q, a, b)
            equal += e
            less += l
        s = stretch(2 * (n - 1), equal, less)
        if s is None:
            return None
        if s:
            out.add(tuple(s))
    return out


# Three parts. A nut that only turns, a bolt that only slides, and the frame.
NUT = 3, [(0, 2, [((0, 0), (1, 0))]),          # the nut stays level
          (1, 2, [((0, -1), (0, 0))]),         # the bolt is keyed
          (0, 1, [((0, 0), (1, 1))])]          # thread between nut and bolt

# Five parts. A, B, C, E and the frame D. All pins are single cells, all slots run along the turn, along
# the shaft or along a thread of one layer a click.
A, B, C, E, D = range(5)
FIVE = 5, [(A, D, [((0, 0), (1, 1))]),                          # thread
           (B, C, [((-1, -1), (0, 0))]),                        # thread
           (B, D, [((-1, 0), (0, 0))]),                         # level
           (C, D, [((0, 0), (0, 1))]),                          # key
           (E, B, [((0, 0), (0, 1))]),                          # key
           (E, C, [((-1, 0), (0, 0))]),                         # level
           (E, A, [((0, 0), (-1, 0)), ((-1, 0), (-1, -1))])]    # a slot with one corner


def main():
    print("Determinants of rigid sets of contacts")
    for n, leads in ((2, (0,)), (3, (0,)), (4, (0,)), (2, (0, 1)), (3, (0, 1)), (4, (0, 1)),
                     (2, (0, 2)), (3, (0, 2)), (2, (1, 3)), (3, (1, 3))):
        print("  parts", n, "leads", leads, stop_sizes(n, leads))
    print("kinds of moves for two and three parts", [len(move_kinds(n)) for n in (2, 3)])
    stops = half_stops()
    print("half stops of four parts", len(stops), "all simple", all(map(half_stop_is_simple, stops)))
    for name, (n, slots) in (("nut and bolt", NUT), ("five parts", FIVE)):
        print(name)
        for s in sorted(arrangements(n, slots)):
            print("  ", *[" ".join(map(str, x)) for x in s], sep="   ")


if __name__ == "__main__":
    main()
