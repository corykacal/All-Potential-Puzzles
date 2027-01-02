"""Three flat mazes of side O(sqrt(m log m)) for any graph with m edges, for research/cube_travel.md.

A line system has posts (i,j) along z, x-rails (j,k) and y-rails (i,l). A post meets an x-rail when (i,k) is a notch of the
xz face and a y-rail when (j,l) is a notch of the yz face. faces() cuts any line system as three flat mazes.
compile_graph() sends the two ends of every edge through a switching network whose stages all fit one line system.

Run  python -B lab/cube_travel.py 16 24  to compile a random graph with 16 vertices and 24 edges, or
python -B lab/cube_travel.py --size 3000000  for the travel of any graph with that many ends, without compiling it.
"""
from collections import namedtuple
import random
import sys

Lines = namedtuple('Lines', 'size posts xrails yrails xnotches ynotches')
STEP = 5


def faces(lines):
    """Post (i,j) stands at x = 5i+2, y = 5j+2. Rail levels are 3 apart, all x-rails below all y-rails."""
    wide, deep, low, high = lines.size
    xs, ys, zs = range(STEP*wide-1), range(STEP*deep-1), range(3*(low+high)-1)
    xy = {(x, STEP*j) for x in xs for j in range(deep)} | {(STEP*i, y) for y in ys for i in range(wide)}
    for i, j in lines.posts:
        x, y = STEP*i+2, STEP*j+2
        xy |= {(x, y), (x+1, y), (x+1, y-1), (x, y+1), (x-1, y+1)}
    xz = {(STEP*i+2, z) for i in range(wide) for z in zs} | {(x, 3*k) for k in range(low) for x in xs}
    yz = {(STEP*j+2, z) for j in range(deep) for z in zs} | {(y, 3*(low+l)) for l in range(high) for y in ys}
    xz |= {(STEP*i+3, 3*k+1) for i, k in lines.xnotches}
    yz |= {(STEP*j+3, 3*(low+l)+1) for j, l in lines.ynotches}
    for j, k in lines.xrails:
        yz |= {(STEP*j, 3*k), (STEP*j, 3*k+1), (STEP*j+1, 3*k+1)}
    for i, l in lines.yrails:
        z = 3*(low+l)
        xz |= {(STEP*i, z), (STEP*i, z+1), (STEP*i+1, z+1)}
    return xy, xz, yz


def travel(wide, deep, low, high):
    return STEP*wide-2, STEP*deep-2, 3*(low+high)-2


def switches(out, order):
    """Settings of a rearrangeable network. out[i] is the exit of entrance i. The stages flip the bits of a strand in the
    given order and back again. Returns (bit, entrances that flip) for each of the 2*len(order)-1 stages."""
    size = 1 << len(order)
    if sorted(out) != list(range(size)):
        raise ValueError('need a permutation of a power of two')
    here, there = list(range(size)), list(out)
    first, last = [], []
    for c in order[:-1]:
        at, to = {p: s for s, p in enumerate(here)}, {p: s for s, p in enumerate(there)}
        half = [None]*size
        for s in range(size):
            while half[s] is None:              # s takes half 0, its partner at the exit half 1, whose partner takes 0 ...
                half[s] = 0
                s = to[there[s] ^ 1 << c]
                half[s] = 1
                s = at[here[s] ^ 1 << c]
        for stages, places in ((first, here), (last, there)):
            moved = {s for s in range(size) if (places[s] >> c & 1) != half[s]}
            stages.append((c, moved))
            for s in moved:
                places[s] ^= 1 << c
    return first+[(order[-1], {s for s in range(size) if here[s] != there[s]})]+last[::-1]


def counts(a, b):
    """Numbers of x lanes, y lanes, x levels and y levels for 2^b rows of 2^a strands."""
    row, rows = 1 << a, 1 << b
    return row*(2*a+2*b), 2*rows, row*(4*a+2*b-1)+row-1+row//2, 5*rows-1


def shape(strands):
    """The pair a, b with room for all strands and the smallest largest travel."""
    bits = max(2, (strands-1).bit_length())
    return min(((a, bits-a) for a in range(1, bits)), key=lambda t: max(travel(*counts(*t))))


def compile_graph(n, edges, a=None, b=None):
    """Return lines, homes, doors. homes[v] is a pose of station v. A door is the first pose of an edge beside a station."""
    edges = [tuple(e) for e in edges]
    if n < 1 or any(len(e) != 2 or not 0 <= min(e) <= max(e) < n for e in edges):
        raise ValueError('vertices are 0..n-1 and an edge is a pair of them')
    ends = [(v, 2*i+s) for v in range(n) for i, e in enumerate(edges) for s in (0, 1) if e[s] == v]
    ends += [(v, None) for v in sorted(set(range(n))-{v for v, _ in ends})]
    if a is None:
        a, b = shape(len(ends))
    row, rows = 1 << a, 1 << b
    if len(ends) > row*rows or a < 1 or b < 1:
        raise ValueError('too many ends for this shape')
    # consecutive ends of a vertex are neighbours in a row, or meet at the end of a row where the order turns back
    place = [(y, p if y % 2 == 0 else row-1-p) for y in range(rows) for p in range(row)][:len(ends)]
    out = [None]*(row*rows)
    for (y, p), (_, goal) in zip(place, ends):
        out[y*row+p] = goal
    spare = iter(sorted(set(range(row*rows))-set(out)))
    out = [next(spare) if t is None else t for t in out]
    plan = switches(out, list(range(a))+[a+t for t in range(b-1, -1, -1)])
    x_up, y_up = plan[:a], plan[a:a+b]                                 # order of the bits on the way in
    y_down, x_down = [(a, set())]+plan[a+b:a+2*b-1], plan[a+2*b-1:]   # and back. The first step back never flips

    low, high, xnotches, ynotches = {}, {}, set(), set()

    def level(table, notches, key, *lanes):
        notches.update((lane, table.setdefault(key, len(table))) for lane in lanes)

    def lane(y, side):
        return 2*y+side

    def shuffle(y):
        return (y << 1 | y >> (b-1)) & (rows-1)

    def unshuffle(y):
        return y >> 1 | (y & 1) << (b-1)
    for p in range(row-1):
        level(low, xnotches, ('same', p), p, p+1)
    for y in range(rows-1):
        level(high, ynotches, ('turn', y), lane(y, 0), lane(y+1, 0))
    for side in (0, 1):
        for y in range(rows):
            for f in (0, 1):
                level(high, ynotches, (side, y, f), lane(y, side), lane(shuffle(y) ^ f, 1-side))
    column = 0
    moves = [('flip', c) for c, _ in x_up]+[('move', None)]*(2*b-1)+[('flip', c) for c, _ in x_down]
    for kind, c in moves:
        for p in range(row):
            for f in ((0, 1) if kind == 'flip' else (0,)):
                level(low, xnotches, (column, p, f), column*row+p, (column+1)*row+(p ^ f << c if f else p))
        column += 1
    for q in range(row//2):
        level(low, xnotches, ('pair', q), column*row+2*q, column*row+2*q+1)

    posts, xrails, yrails, homes, doors, last = set(), set(), set(), {}, set(), {}
    for r, ((y, p), (v, goal)) in enumerate(zip(place, ends)):
        posts.add((p, lane(y, 0)))
        homes.setdefault(v, (STEP*p+2, STEP*lane(y, 0)+2, 2))
        if r and ends[r-1][0] == v:
            above, beside = place[r-1]
            if above == y:
                xrails.add((lane(y, 0), low['same', min(p, beside)]))
            else:
                yrails.add((p, high['turn', above]))
        if goal is None:
            continue
        strand, col, side = y*row+p, 0, 0
        for c, flips in x_up:
            f = strand in flips
            if col == 0:
                doors.add((STEP*p+3, STEP*lane(y, 0)+1, 3*low[0, p, f]+1))
            xrails.add((lane(y, 0), low[col, p, f]))
            p, col = p ^ f << c, col+1
            posts.add((col*row+p, lane(y, 0)))
        for t, (_, flips) in enumerate(y_up+y_down):
            f = strand in flips
            if t < b:
                key = side, y, f
                y = shuffle(y) ^ f
            else:
                y = unshuffle(y ^ f)
                key = 1-side, y, f
            yrails.add((col*row+p, high[key]))
            side = 1-side
            posts.add((col*row+p, lane(y, side)))
            if t < 2*b-1:
                xrails.add((lane(y, side), low[col, p, 0]))
                col += 1
                posts.add((col*row+p, lane(y, side)))
        for c, flips in x_down:
            f = strand in flips
            xrails.add((lane(y, 0), low[col, p, f]))
            p, col = p ^ f << c, col+1
            posts.add((col*row+p, lane(y, 0)))
        last[goal] = p, y
    for i in range(len(edges)):
        (p, y), (q, z) = last[2*i], last[2*i+1]
        assert y == z and p ^ q == 1, 'partners did not meet'
        xrails.add((lane(y, 0), low['pair', p//2]))
    size = row*(column+1), 2*rows, len(low), len(high)
    assert size == counts(a, b)
    return Lines(size, posts, xrails, yrails, xnotches, ynotches), homes, doors


def main(words):
    if words[:1] == ['--size']:
        a, b = shape(int(words[1]))
        print(2**b, 'rows of', 2**a, 'ends, travel', *travel(*counts(a, b)))
        return
    n, m = (int(w) for w in words) if len(words) == 2 else (16, 24)
    rng = random.Random(1)
    edges = [tuple(rng.sample(range(n), 2)) for _ in range(m)]
    lines, homes, doors = compile_graph(n, edges)
    print('lanes and levels', *lines.size, ' travel', *travel(*lines.size), ' open pairs', *map(len, faces(lines)))


if __name__ == '__main__':
    main(sys.argv[1:])
