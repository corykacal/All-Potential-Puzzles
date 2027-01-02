"""The two machines of proofs/OneMaze.lean and proofs/ThreeMazes.lean, for research/bars/three_mazes_lean.md.

A pose is a triple (x, y, z) of integers. It is legal when each of its three pairs is allowed, and one
step changes one coordinate by one. Both constructors take any graph with vertices 0..n-1 and a list
of edges (tail, head). Loops and parallel edges are allowed.

one_maze(n, edges)       one free board and the same fixed comb twice, with three positions of z
gate_machine(n, edges)   two free flat mazes and the fixed rule gate between y and z
drawing(points, arcs)    the gate machine of any set of arcs without crossings on up to four pages

Each returns Machine(xy, xz, yz, legal): three rules as functions and the set of legal poses.
Run  python -B lab/three_mazes_lean.py 3 01 12 20  to print the board of a triangle.
"""
from collections import namedtuple
import sys

PAGES = ('up', 'down', 'front', 'back')
CORNERS = {(1, 1), (1, -1), (-1, 1)}
Machine = namedtuple('Machine', 'xy xz yz legal')
Arc = namedtuple('Arc', 'left right page height')


def comb(t, row):
    """The fixed comb. Row 0 is open, row 1 has pairs of holes, row 2 misses every fourth hole."""
    return {0: True, 1: t % 4 >= 2, 2: t % 4 != 0}.get(row, False)


def gate(y, z):
    """Exactly one of y and z is home, or the pair is one of three corners of the ring around home."""
    return (y == 0) != (z == 0) or (y, z) in CORNERS


def machine(xy, xz, yz, width, depth, height):
    """Collect the legal poses in a box. Each side is a range."""
    legal = set()
    for x in width:
        ys = [y for y in depth if xy(x, y)]
        zs = [z for z in height if xz(x, z)]
        legal |= {(x, y, z) for y in ys for z in zs if yz(y, z)}
    return Machine(xy, xz, yz, legal)


def board(n, edges):
    """The free board: avenues x = 4v+1, streets y = 4e+1 and two single cells for each edge."""
    cells = {(4*a+2, 4*e+3) for e, (a, _) in enumerate(edges)}
    cells |= {(4*b+3, 4*e+2) for e, (_, b) in enumerate(edges)}

    def allowed(x, y):
        return 0 <= x <= 4*n and 0 <= y <= 4*len(edges) and (x % 4 == 1 or y % 4 == 1 or (x, y) in cells)
    return allowed


def one_maze(n, edges):
    return machine(board(n, edges), lambda x, z: comb(x, 2-z), comb,
                   range(-1, 4*n+2), range(-1, 4*len(edges)+2), range(-1, 4))


def drawing(points, arcs, rear=True):
    """The machine of a drawing. With rear every spine point has a door to the back page."""
    highway = {(x, 0) for x in range(2*points-1)}
    page = {name: {(2*p, 1) for p in range(points) if rear or name != 'back'} for name in PAGES}
    for a, b, name, h in arcs:
        page[name] |= {(2*p, t) for p in (a, b) for t in range(1, h+1)}
        page[name] |= {(x, h) for x in range(2*a, 2*b+1)}
    first = highway | page['up'] | {(x, -t) for x, t in page['down']}
    second = highway | page['front'] | {(x, -t) for x, t in page['back']}
    top = 1+max([1]+[arc.height for arc in arcs])
    return machine(lambda x, y: (x, y) in first, lambda x, z: (x, z) in second, gate,
                   range(-1, 2*points+1), range(-top, top+1), range(-top, top+1))


def wide(arcs):
    """Heights for arcs (left, right, page) without crossings: an arc of length l runs at height 2l+1."""
    return [Arc(a, b, page, 2*(b-a)+1) for a, b, page in arcs]


def disjoint(points, arcs):
    """The conditions on a drawing in Lean: order, height at least three, and arcs of a page apart."""
    for i, (a, b, page, h) in enumerate(arcs):
        if not (0 <= a < b < points and h >= 3):
            return False
        for c, d, other, k in arcs[:i]+arcs[i+1:]:
            if page == other and (a < c < b or a < d < b) and k+2 > h:
                return False
            if (a, b, page) == (c, d, other) and abs(h-k) < 2:
                return False
    return True


def knot(n, block, v):
    """Spine point of the strand of v in a block. Nested arcs reverse the order in every block."""
    return block*n + (v if block % 2 == 0 else n-1-v)


def weave(n, edges):
    """The drawing used in the proof: number of spine points and arcs on three pages."""
    arcs = [Arc(knot(n, s, v), knot(n, s+1, v), PAGES[s % 2], 2*(n-knot(n, s, v)+s*n)+1)
            for s in range(2*len(edges)) for v in range(n)]
    arcs += [Arc(knot(n, 2*e, a), knot(n, 2*e+1, b), 'front', 3) for e, (a, b) in enumerate(edges)]
    return (2*len(edges)+1)*n, arcs


def gate_machine(n, edges):
    return drawing(*weave(n, edges), rear=False)


def neighbours(pose):
    for i in range(3):
        for d in (-1, 1):
            yield pose[:i]+(pose[i]+d,)+pose[i+1:]


def main(words):
    words = words or ['3', '01', '12', '20']
    n, edges = int(words[0]), [(int(w[0]), int(w[1])) for w in words[1:]]
    allowed = board(n, edges)
    print('The free board. A dot is open and # is solid. x runs to the right and y runs up.')
    for y in range(4*len(edges), -1, -1):
        name = f'edge {edges[y//4][0]}{edges[y//4][1]}' if y % 4 == 1 else ''
        print(f'{y:4d}  '+''.join('.' if allowed(x, y) else '#' for x in range(4*n+1)), name)
    print('The comb. Use it for (y, z), and upside down for (x, z).')
    for row in (2, 1, 0):
        print(f'{row:4d}  '+''.join('.' if comb(t, row) else '#' for t in range(4*max(n, len(edges))+1)))
    for name, m in (('one maze', one_maze(n, edges)), ('gate', gate_machine(n, edges))):
        sides = ['{} to {}'.format(min(p[i] for p in m.legal), max(p[i] for p in m.legal)) for i in range(3)]
        print(f'{name}: {len(m.legal)} legal poses, x {sides[0]}, y {sides[1]}, z {sides[2]}')


if __name__ == '__main__':
    main(sys.argv[1:])
