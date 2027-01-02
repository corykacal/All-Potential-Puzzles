"""Loops of a puzzle made of unit cubes, counted from its whole placements.

Parts are finite sets of cells. They slide in a box and around fixed cells and never turn. Three
ways to count the connected pieces and the independent loops of the space of placements:

    whole_steps   corners are the legal whole placements, edges the whole steps of a group of parts,
                  and the only relations are triangles and squares
    single_steps  the same with steps of single parts and squares, for rectangular blocks
    convex        no whole placements at all: the space is cut into convex pieces, one side for every
                  pair of cells, and the loops are read from the way the pieces meet; it also works
                  with a gap of r/N of a cell between neighbours

Run `python -B lab/whole_step_loops.py` for the examples of research/universal/whole_step_loops.md.
"""
from dataclasses import dataclass
from itertools import combinations, product


@dataclass(frozen=True)
class Puzzle:
    box: tuple          # size of the box along every axis
    parts: tuple        # cells of every part, given for the part at the place (0, 0, ...)
    fixed: tuple = ()   # cells that never move


def solid(text, *more):
    """Cells of a drawing. Rows are the first axis, columns the second, drawings the third."""
    layers = [layer.split('/') for layer in (text, *more)]
    flat = len(layers) == 1
    return tuple((i, j) if flat else (i, j, k) for k, rows in enumerate(layers)
                 for i, row in enumerate(rows) for j, c in enumerate(row) if c == '#')


def block(*size):
    return tuple(product(*map(range, size)))


# ---------------------------------------------------------------- linear algebra

def rank(columns, p=2):
    """Rank over the field with p elements. A column is a dictionary from rows to entries."""
    pivots = {}
    for col in columns:
        col = {r: v % p for r, v in col.items() if v % p}
        while col:
            low = max(col)
            if low not in pivots:
                inverse = pow(col[low], -1, p)
                pivots[low] = {r: v*inverse % p for r, v in col.items()}
                break
            k = col[low]
            for r, v in pivots[low].items():
                w = (col.get(r, 0) - k*v) % p
                if w:
                    col[r] = w
                else:
                    col.pop(r, None)
    return len(pivots)


def count(corners, edges, faces, p=2):
    """Connected pieces and independent loops. Edges are pairs, faces are signed sums of edges."""
    root = {v: v for v in corners}

    def find(v):
        while root[v] != v:
            root[v] = root[root[v]]
            v = root[v]
        return v
    pieces = len(corners)
    for a, b in edges:
        a, b = find(a), find(b)
        if a != b:
            root[a] = b
            pieces -= 1
    number = {e: i for i, e in enumerate(edges)}
    columns = []
    for face in faces:
        col = {}
        for sign, e in face:
            col[number[e]] = col.get(number[e], 0) + sign
        columns.append(col)
    return pieces, len(edges) - (len(corners) - pieces) - rank(columns, p)


# ---------------------------------------------------------------- whole placements

def add(cell, place):
    return tuple(c+x for c, x in zip(cell, place, strict=True))


def legal_places(puzzle):
    """All legal whole placements, each one tuple of numbers, axis by axis for every part."""
    dim, fixed = len(puzzle.box), set(puzzle.fixed)
    spots = []
    for part in puzzle.parts:
        low = [min(c[x] for c in part) for x in range(dim)]
        high = [max(c[x] for c in part) for x in range(dim)]
        spots.append([])
        for place in product(*(range(-l, size-h) for l, h, size in
                               zip(low, high, puzzle.box, strict=True))):
            cells = frozenset(add(c, place) for c in part)
            if not cells & fixed:
                spots[-1].append((place, cells))
    found = []

    def go(i, place, used):
        if i == len(spots):
            found.append(place)
            return
        for spot, cells in spots[i]:
            if not cells & used:
                go(i+1, place+spot, used | cells)
    go(0, (), frozenset())
    return found


def groups(puzzle):
    """The steps of every nonempty group along every axis, as vectors."""
    n, dim = len(puzzle.parts), len(puzzle.box)
    return [[tuple(int(y == x and p in some) for p in range(n) for y in range(dim))
             for k in range(1, n+1) for some in combinations(range(n), k)] for x in range(dim)]


def whole_steps(puzzle, p=2, legal=None):
    """Pieces and loops of the complex of whole steps with its triangles and squares."""
    legal = set(legal_places(puzzle) if legal is None else legal)
    steps = groups(puzzle)
    edges, faces = [], []
    for g in legal:
        ends = [[(s, h) for s in axis if (h := add(g, s)) in legal] for axis in steps]
        for axis in ends:
            edges += [(g, h) for _, h in axis]
            for (s, h), (t, k) in product(axis, repeat=2):
                if s != t and all(a <= b for a, b in zip(s, t, strict=True)):
                    faces.append(((1, (g, h)), (1, (h, k)), (-1, (g, k))))
        for one, two in combinations(ends, 2):
            for (s, h), (t, j) in product(one, two):
                k = add(h, t)
                if k in legal:
                    faces.append(((1, (g, h)), (1, (h, k)), (-1, (g, j)), (-1, (j, k))))
    return count(legal, edges, faces, p)


def single_steps(puzzle, p=2, legal=None):
    """The same with steps of one part at a time. Only squares remain. Meant for blocks."""
    legal = set(legal_places(puzzle) if legal is None else legal)
    size = len(puzzle.parts)*len(puzzle.box)
    steps = [tuple(int(i == j) for i in range(size)) for j in range(size)]
    edges, faces = [], []
    for g in legal:
        ends = [(s, h) for s in steps if (h := add(g, s)) in legal]
        edges += [(g, h) for _, h in ends]
        for (s, h), (t, j) in combinations(ends, 2):
            k = add(h, t)
            if k in legal:
                faces.append(((1, (g, h)), (1, (h, k)), (-1, (g, j)), (-1, (j, k))))
    return count(legal, edges, faces, p)


# ---------------------------------------------------------------- convex pieces

def possible(bonds, n, r, N):
    """Is there a real placement in which j is at least N*k - r units ahead of i for all bonds?

    Part n is the box. There is a placement exactly when no cycle of bonds has a positive sum."""
    far = [0]*(n+1)
    for _ in range(n+1):
        moved = False
        for (i, j), k in bonds.items():
            if far[i]+N*k-r > far[j]:
                far[j] = far[i]+N*k-r
                moved = True
        if not moved:
            return True
    return False


def meet(a, b):
    c = dict(a)
    for key, k in b.items():
        c[key] = max(k, c.get(key, k))
    return c


def pieces(puzzle, r=0, N=1):
    """Convex pieces that cover the legal placements. A piece has one list of bonds per axis."""
    n, dim = len(puzzle.parts), len(puzzle.box)
    start = []
    for x in range(dim):
        bonds = {}
        for i, part in enumerate(puzzle.parts):
            bonds[n, i] = -min(c[x] for c in part)
            bonds[i, n] = max(c[x] for c in part)+1-puzzle.box[x]
        start.append(bonds)
    demands = [(i, j, c, d) for i, j in combinations(range(n), 2)
               for c in puzzle.parts[i] for d in puzzle.parts[j]]
    demands += [(i, n, c, d) for i in range(n) for c in puzzle.parts[i] for d in puzzle.fixed]
    found = set()

    def go(at, piece):
        while at < len(demands):
            i, j, c, d = demands[at]
            sides = [(x, *side) for x in range(dim)
                     for side in (((i, j), c[x]+1-d[x]), ((j, i), d[x]+1-c[x]))]
            if any(piece[x].get(key, k-1) >= k for x, key, k in sides):
                at += 1
                continue
            for x, key, k in sides:
                more = meet(piece[x], {key: k})
                if possible(more, n, r, N):
                    go(at+1, [*piece[:x], more, *piece[x+1:]])
            return
        found.add(tuple(frozenset(b.items()) for b in piece))
    if all(possible(b, n, r, N) for b in start):
        go(0, start)
    found = [[dict(b) for b in piece] for piece in found]

    def inside(a, b):
        return all(a[x].get(key, k-1) >= k for x in range(dim) for key, k in b[x].items())
    keep = []
    for a in sorted(found, key=lambda a: sum(len(b) for b in a)):
        if not any(inside(a, b) for b in keep):
            keep = [b for b in keep if not inside(b, a)]+[a]
    return keep


def locked(puzzle, limit=3000):
    """Can some moving parts hold each other so that along one axis they only move together?

    Looks for a ring of bonds between moving parts with sum zero in every meet of convex pieces.
    Without such a ring, steps of single parts and squares have the same loops as whole steps."""
    n = len(puzzle.parts)

    def ring(bonds):
        far = [[bonds.get((i, j), -10**9) for j in range(n)] for i in range(n)]
        for k, i, j in product(range(n), repeat=3):
            far[i][j] = max(far[i][j], far[i][k]+far[k][j])
        return any(far[i][i] == 0 for i in range(n))
    cover = pieces(puzzle)
    todo, seen = list(cover), set()
    while todo:
        a = todo.pop()
        key = tuple(frozenset(b.items()) for b in a)
        if key in seen:
            continue
        seen.add(key)
        if len(seen) > limit:
            raise ValueError('too many meets of convex pieces')
        if any(map(ring, a)):
            return True
        for b in cover:
            c = [meet(u, v) for u, v in zip(a, b, strict=True)]
            if all(possible(u, n, 0, 1) for u in c):
                todo.append(c)
    return False


def convex(puzzle, r=0, N=1, p=2, limit=400):
    """Pieces and loops from the nerve of the convex pieces, with a gap of r/N of a cell."""
    n = len(puzzle.parts)
    cover = pieces(puzzle, r, N)
    if len(cover) > limit:
        raise ValueError(f'{len(cover)} convex pieces are too many')

    def join(a, b):
        c = [meet(u, v) for u, v in zip(a, b, strict=True)]
        return c if all(possible(u, n, r, N) for u in c) else None
    edges = {(i, j): c for i, j in combinations(range(len(cover)), 2)
             if (c := join(cover[i], cover[j]))}
    after = {}
    for i, j in edges:
        after.setdefault(i, []).append(j)
    faces = [((1, (i, j)), (1, (j, k)), (-1, (i, k))) for (i, j), c in edges.items()
             for k in after.get(j, ()) if (i, k) in edges and join(c, cover[k])]
    return count(range(len(cover)), list(edges), faces, p)


# ---------------------------------------------------------------- a groove inside the gap

def groove_solids(entry=True):
    """A floor of three by three cells and a block of one cell, both made of fine cubes.

    Nine fine cubes lie along a cell and every outer face may lose two layers. In its two upper
    layers the floor keeps a ring shaped groove under a lip. The block loses two layers everywhere
    but keeps a small pin with a wide head below. The lip has one opening for the head."""
    N, trim = 9, 2
    ring = {(x, y) for x in range(11, 16) for y in range(11, 16) if x in (11, 15) or y in (11, 15)}
    disc = list(product((-1, 0, 1), repeat=2))
    cavity = {(x+a, y+b) for x, y in ring for a, b in disc}
    mouth = ring | ({(11+a, 11+b) for a, b in disc} if entry else set())
    floor = {(x, y, z) for x in range(3*N) for y in range(3*N) for z in range(-N, 0)
             if not (z == -1 and (x, y) in mouth or z == -2 and (x, y) in cavity)}
    block = set(product(range(trim, N-trim), repeat=3))
    block |= {(4, 4, 1)} | {(4+a, 4+b, 0) for a, b in disc}
    return N, trim, floor, block


def grooved(entry=True):
    """Legal places of the block near the floor: with full cells, as printed, with trimmed cells."""
    N, trim, floor, block = groove_solids(entry)
    window = list(product(range(5, 14), range(5, 14), range(-5, 4)))
    full = {p for p in window if p[2] >= 0}
    cells = {p for p in window if p[2] >= -2*trim}
    printed = {p for p in window if not any(add(c, p) in floor for c in block)}
    if not full <= printed <= cells:
        raise ValueError('The printed parts leave their cells or lose more than the trim')
    return full, printed, cells


def cubes_count(places, p=2):
    """Pieces and loops for one moving part, from its legal whole places."""
    one = Puzzle((1,)*len(next(iter(places))), (((0,)*len(next(iter(places))),),))
    return whole_steps(one, p, places)


S = block(1, 1)
EXAMPLES = {
    'two squares in a 2 by 2 tray': Puzzle((2, 2), (S, S)),
    'three squares in a 2 by 2 tray': Puzzle((2, 2), (S,)*3),
    'three squares in a 2 by 3 tray': Puzzle((2, 3), (S,)*3),
    'three squares in a 3 by 3 tray': Puzzle((3, 3), (S,)*3),
    'domino and two squares in a 2 by 3 tray': Puzzle((2, 3), (block(1, 2), S, S)),
    'one square around a post': Puzzle((3, 3), (S,), ((1, 1),)),
    'peg in a ring, 5 by 5 tray': Puzzle((5, 5), (solid('###/#.#/###'), S)),
    'hook in hook, 3 by 5 tray': Puzzle((3, 5), (solid('###/#.#/#.#'), solid('.#/.#/##'))),
    'three bars in a 2 by 2 by 3 box': Puzzle((2, 2, 3), (block(1, 1, 2),)*3),
    'two unit cubes in a 2 by 2 by 2 box': Puzzle((2, 2, 2), (block(1, 1, 1),)*2),
}


def main():
    print('pieces and loops of the space of placements')
    print(f'{"puzzle":42}{"places":>7}  {"whole":8}{"single":8}{"convex":8}{"small gap":10}'
          'size of that gap')
    for name, puzzle in EXAMPLES.items():
        n = len(puzzle.parts)
        places = legal_places(puzzle)
        whole = whole_steps(puzzle, 2, places)
        single = single_steps(puzzle, 2, places)
        N = 100*(n+1)
        try:
            exact, play = convex(puzzle), convex(puzzle, 99, N)
        except ValueError:
            exact = play = '-'
        print(f'{name:42}{len(places):7}  {whole!s:8}{single!s:8}{exact!s:8}{play!s:10}'
              f'99/{N} of a cell'
              f'{", groups needed" if whole != single else ""}')
    tray = EXAMPLES['three squares in a 2 by 2 tray']
    print('\nthree squares in a 2 by 2 tray, gap just below and at 1/4 of a cell:',
          convex(tray, 249, 1000), convex(tray, 1, 4))
    print('a groove inside the gap, full, printed, trimmed cells:',
          *map(cubes_count, grooved()))
    print('the same groove without an opening:', *map(cubes_count, grooved(entry=False)))


if __name__ == '__main__':
    main()
