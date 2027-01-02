"""One hidden slider in place of loose walls. See research/universal/hidden_slider.md.

A machine is (sizes, rules). Bar i takes the positions 0, ..., sizes[i]-1.
rules[i, j] with i < j is the set of allowed pairs. A missing entry allows all.
A slider between bars i and j is given by two lists of ranges (low, high). While
bar i is at v the slider may take only the positions low <= w <= high of entry v
of the first list, and likewise for bar j and the second list.
"""

from itertools import combinations, product


def rule_of(machine, i, j):
    """The allowed pairs of bars i < j, free pairs written out."""
    sizes, rules = machine
    return rules.get((i, j), set(product(range(sizes[i]), range(sizes[j]))))


def legal(machine):
    """All legal positions, built bar by bar."""
    sizes, rules = machine
    found = [()]
    for j, size in enumerate(sizes):
        own = [(i, rules[i, j]) for i in range(j) if (i, j) in rules]
        found = [p+(v,) for p in found for v in range(size)
                 if all((p[i], v) in rule for i, rule in own)]
    return set(found)


def loose_cells(rows, columns, rule):
    """Closed cells that do not reach the rim through closed cells sharing sides."""
    wall = set(product(range(rows), range(columns)))-set(rule)
    stack = [(r, c) for r, c in wall if r in (0, rows-1) or c in (0, columns-1)]
    wall -= set(stack)
    while stack:
        r, c = stack.pop()
        for q in ((r-1, c), (r+1, c), (r, c-1), (r, c+1)):
            if q in wall:
                wall.remove(q)
                stack.append(q)
    return wall


def one_piece(rows, columns, rule):
    """The slot is connected and no piece of wall is loose."""
    left = set(rule)
    if left:
        stack = [left.pop()]
        while stack:
            r, c = stack.pop()
            for q in ((r-1, c), (r+1, c), (r, c-1), (r, c+1)):
                if q in left:
                    left.remove(q)
                    stack.append(q)
    return not left and not loose_cells(rows, columns, rule)


def apart(first, second):
    """Cells that a slider with these ranges closes: the two ranges do not meet."""
    return {(a, b) for a, (l, h) in enumerate(first) for b, (k, g) in enumerate(second)
            if h < k or g < l}


def joined(ranges):
    """Ranges of neighbouring positions share a position of the slider."""
    return all(max(a[0], b[0]) <= min(a[1], b[1]) for a, b in zip(ranges, ranges[1:]))


def add_slider(machine, i, j, length, first, second):
    """Open every cell that the slider closes and add the slider as a last bar.

    The play stays the same when all these cells are closed in the maze one starts from.
    """
    sizes, rules = tuple(machine[0]), dict(machine[1])
    assert i < j and len(first) == sizes[i] and len(second) == sizes[j]
    assert all(0 <= l <= h < length for l, h in list(first)+list(second))
    assert joined(first) and joined(second)
    new = len(sizes)
    rules[i, j] = rule_of(machine, i, j) | apart(first, second)
    for bar, ranges in ((i, first), (j, second)):
        rules[bar, new] = {(v, w) for v, (l, h) in enumerate(ranges) for w in range(l, h+1)}
    return sizes+(length,), rules


def close_product(machine, i, rows, j, columns):
    """Two positions. At 0 bar i stays out of the rows, at 1 bar j out of the columns."""
    first = [(1, 1) if v in rows else (0, 1) for v in range(machine[0][i])]
    second = [(0, 0) if v in columns else (0, 1) for v in range(machine[0][j])]
    return add_slider(machine, i, j, 2, first, second)


def close_cell(machine, i, a, j, b):
    """Open the closed cell (a, b) of bars i < j and add the slider that closes it."""
    return close_product(machine, i, {a}, j, {b})


def close_two(machine, i, j, one, two):
    """One slider with two positions for two closed cells in lines that do not touch."""
    (a, b), (c, d) = one, two
    assert abs(a-c) > 1 and abs(b-d) > 1
    first = [(0, 0) if v == a else (1, 1) if v == c else (0, 1) for v in range(machine[0][i])]
    second = [(1, 1) if v == b else (0, 0) if v == d else (0, 1) for v in range(machine[0][j])]
    return add_slider(machine, i, j, 2, first, second)


def diagonal(m):
    """An open square of side 2m+1 with the m posts (2k+1, 2k+1)."""
    n = 2*m+1
    return (n, n), {(0, 1): set(product(range(n), repeat=2))-{(2*k+1, 2*k+1) for k in range(m)}}


def hide_diagonal(m):
    """The posts of diagonal(m) in pairs, one slider with two positions for each pair."""
    machine = diagonal(m)
    for k in range(0, m-1, 2):
        machine = close_two(machine, 0, 1, (2*k+1, 2*k+1), (2*k+3, 2*k+3))
    if m % 2:
        machine = close_cell(machine, 0, 2*m-1, 1, 2*m-1)
    return machine


# ---------------------------------------------------------------- every graph

def town(n, edges):
    """Three bars h, a, b for a graph on 0, ..., n-1 given by a list of pairs (tail, head).

    h has 3, a has 3n and b has 4m+1 positions. The vertex v owns the double line
    a = 3v, 3v+1 and the edge e the triple line b = 4e+1, 4e+2, 4e+3. The doors are
    the cells (3v+1, 4e+1) for the tail v of e and (3v+1, 4e+3) for the head.
    """
    m = len(edges)
    A, B = range(3*n), range(4*m+1)
    door = {(3*v+1, 4*e+1+2*side) for e, pair in enumerate(edges) for side, v in enumerate(pair)}
    low = {(0, a) for a in A if a % 3 != 2} | {(1, a) for a in A if a % 3 == 1} | {(2, a) for a in A}
    high = {(0, b) for b in B} | {(1, b) for b in B if b % 2} | {(2, b) for b in B if b % 4}
    board = {(a, b) for a in A for b in B if a % 3 != 1 or b % 2 == 0} | door
    return (3, 3*n, 4*m+1), {(0, 1): low, (0, 2): high, (1, 2): board}


def ends(edges):
    """The vertex wanted at each position of b, or None."""
    out = [None]*(4*len(edges)+1)
    for e, (tail, head) in enumerate(edges):
        out[4*e+1], out[4*e+3] = tail, head
    return out


def between_doors(machine):
    """The slider for the loose cells (1, 4e+2) of bars h and b. It closes no door."""
    return close_product(machine, 0, {1}, 2, {b for b in range(machine[0][2]) if b % 4 == 2})


def long_slider(n, edges):
    """A slider with two and a slider with n positions replace all loose walls of the town."""
    first = [(a//3, a//3) if a % 3 == 1 else (0, n-1) for a in range(3*n)]
    second = [(0, n-1) if v is None else (v, v) for v in ends(edges)]
    return add_slider(between_doors(town(n, edges)), 1, 2, n, first, second)


def short_sliders(n, edges):
    """Only sliders with two positions: one, and one for each binary digit of the vertices."""
    machine = between_doors(town(n, edges))
    wanted = ends(edges)
    for k in range((n-1).bit_length()):
        def digit(v):
            return (v >> k & 1,)*2
        first = [digit(a//3) if a % 3 == 1 else (0, 1) for a in range(3*n)]
        second = [(0, 1) if v is None else digit(v) for v in wanted]
        machine = add_slider(machine, 1, 2, 2, first, second)
    return machine


# --------------------------------------------------------- least numbers, by search

def fewest_sliders(rows, columns, rule, length=2, limit=4):
    """Least number of sliders of this length that close all loose cells and no open cell.

    All sliders with joined ranges are tried. None is returned above the limit.
    """
    loose = frozenset(loose_cells(rows, columns, rule))
    if not loose:
        return 0
    span = [(l, h) for l in range(length) for h in range(l, length)]

    def lists(size):
        level = [(r,) for r in span]
        for _ in range(size-1):
            level = [x+(r,) for x in level for r in span if joined((x[-1], r))]
        return level
    useful = set()
    for first in lists(rows):
        for second in lists(columns):
            shut = apart(first, second)
            if shut and not shut & rule:
                useful.add(frozenset(shut & loose))
    useful = [u for u in useful if u and not any(u < v for v in useful)]
    for k in range(1, limit+1):
        if any(loose == frozenset().union(*choice) for choice in combinations(useful, k)):
            return k
    return None


if __name__ == "__main__":
    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]
    for name, machine in (("one long slider", long_slider(4, edges)),
                          ("short sliders", short_sliders(4, edges))):
        print(name, machine[0], len(legal(machine)), "legal positions")
