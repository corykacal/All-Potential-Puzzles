"""Cubes whose three face mazes stay in one piece. See research/universal/hole_free.md.

A cube is a triple of drawings (xy, xz, yz). Row r, column c of a drawing is
the cell with first coordinate r and second coordinate c. 'o' is cut open and
'#' is wall. The rim around every drawing is wall. A position (x, y, z) of the
three joined rods is legal when all three of its cells are open.

    python -B lab/hole_free.py ring          the smallest loop
    python -B lab/hole_free.py utilities     K3,3 with two positions of x
    python -B lab/hole_free.py petersen      the general construction
    python -B lab/hole_free.py petersen two  the same graph with less travel
    python -B lab/hole_free.py petersen card the version with loose islands
"""

import sys


def drawing(rows, columns, is_open):
    return tuple("".join("o" if is_open(r, c) else "#" for c in range(columns))
                 for r in range(rows))


def check_marks(p, q, marks):
    marks = frozenset(marks)
    if p < 1 or q < 1 or any(not (0 <= i < p and 0 <= j < q) for i, j in marks):
        raise ValueError("marks must be pairs (column, row) inside a p by q table")
    return marks


def two_combs(p, q, keep=lambda y, z: True, middle=0):
    """Two positions of x. Columns i < p and rows j < q all meet, unless keep cuts.

    Each middle line of x gives every meeting one position of its own.
    """
    Y, Z, last = 2*p-1, 2*q-1, middle+1
    return (drawing(last+1, Y, lambda x, y: x == 0 or y % 2 == 0),
            drawing(last+1, Z, lambda x, z: x == last or z % 2 == 0),
            drawing(Y, Z, keep))


def complete(n):
    """The complete graph on n >= 2 vertices with x taking two positions.

    Column i and row j (i, j < n-1) meet exactly when i <= j+1. Vertex i is the
    union of column i and row i-1, joined at their own crossing.
    """
    if n < 2:
        raise ValueError("at least two vertices")
    return two_combs(n-1, n-1, lambda y, z: y <= z+2)


def punch_card(p, q, marks):
    """Three positions of x. Unmarked pairs leave single loose cells of wall,
    except in the last column and the last row, which lie on the rim."""
    marks = check_marks(p, q, marks)
    Y, Z = 3*p-1, 3*q-1
    return (drawing(3, Y, lambda x, y: x == 0 or y % 3 == 1 or (x == 2 and y % 3 == 0)),
            drawing(3, Z, lambda x, z: x == 2 or z % 3 == 1 or (x == 0 and z % 3 == 0)),
            drawing(Y, Z, lambda y, z: not (y % 3 == z % 3 == 1)
                    or (y//3, z//3) in marks))


def pocket_cube(p, q, marks, sheet=False):
    """One-piece faces for the bipartite graph of marks.

    x has 2p+3 positions, y has 4p-1 and z has 3q-1. The first two drawings
    depend on p and q alone. The third has one pocket per mark. With sheet=True
    x gets two more positions. Every open cell is then used by some position,
    provided every row and every column has a mark.
    """
    marks = check_marks(p, q, marks)
    X, Y, Z = 2*p+3, 4*p-1, 3*q-1
    leave = [3+2*(p-1-i) for i in range(p)]

    def tooth(x, y):
        if x == 0:
            return y <= 2*p-2
        if x >= X:
            return y == 2*p if x == X else y >= 2*p
        return any(y == 2*i if x < leave[i] else
                   2*i <= y <= 2*i+2*p if x == leave[i] else
                   y == 2*i+2*p for i in range(p))

    def finger(x, z):
        if x == X:
            return z == 0
        if x >= X-1:
            return z <= 3*q-3
        return z % 3 in ({0, 1} if x in (0, 2) else {1} if x == 1 else {0})

    def board(y, z):
        if y >= 2*p:
            return z <= 3*q-3
        return z % 3 == 0 or (z % 3 == 1 and y % 2 == 0 and (y//2, z//3) in marks)

    travel = X+2*bool(sheet)
    return drawing(travel, Y, tooth), drawing(travel, Z, finger), drawing(Y, Z, board)


def two_sided_cube(p, q, marks):
    """The same graph with about half the travel of x. The lanes enter a central
    room from both ends and the teeth leave them in pairs."""
    marks = check_marks(p, q, marks)
    a = p//2                         # teeth that start left of the room
    b = p-a
    X, Y, Z = 2*max(a, b)+4, 4*p-1, 3*q-1
    start = [2*i if i < a else 2*p+2*i for i in range(p)]
    end = [2*a+2*i for i in range(p)]
    leave = [4+2*(a-1-i) if i < a else 4+2*(i-a) for i in range(p)]
    column = {y: i for i, y in enumerate(start)}

    def tooth(x, y):
        if x == 0:
            return start[0] <= y <= start[-1]
        return any(y == start[i] if x < leave[i] else
                   min(start[i], end[i]) <= y <= max(start[i], end[i])
                   if x == leave[i] else y == end[i] for i in range(p))

    def finger(x, z):
        if x == X-1:
            return z <= 3*q-3
        return z % 3 in ({0, 1} if x in (1, 3) else {1} if x == 2 else {0})

    def board(y, z):
        if 2*a <= y <= 2*a+2*p-2:
            return z <= 3*q-3
        return z % 3 == 0 or (z % 3 == 1 and (column.get(y), z//3) in marks)

    return drawing(X, Y, tooth), drawing(X, Z, finger), drawing(Y, Z, board)


def table(n, edges):
    """Turn a finite graph into a square table of marks.

    Returns (k, marks, crossings). Vertex v is column v together with row v,
    joined by the mark (v, v). Loops and third or later parallel edges are
    subdivided first, which appends vertices n, n+1, ..., k-1 of degree two.
    """
    crossings, k, seen = [], n, {}
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("edge outside the vertex range")
        if u == v:
            crossings += [(u, k), (k, u)]
            k += 1
            continue
        u, v = sorted((u, v))
        seen[u, v] = seen.get((u, v), 0)+1
        if seen[u, v] == 1:
            crossings.append((u, v))
        elif seen[u, v] == 2:
            crossings.append((v, u))
        else:
            crossings += [(u, k), (v, k)]
            k += 1
    marks = [(v, v) for v in range(k)]+crossings
    assert len(set(marks)) == len(marks)
    return k, frozenset(marks), crossings


def graph_cube(n, edges, builder=pocket_cube):
    k, marks, _ = table(n, edges)
    return builder(k, k, marks)


def positions(cube):
    """All legal positions."""
    xy, xz, yz = cube
    return {(x, y, z) for x, (a, b) in enumerate(zip(xy, xz))
            for y, s in enumerate(a) if s == "o"
            for z, t in enumerate(b) if t == "o" and yz[y][z] == "o"}


EXAMPLES = {
    "loop": (2, [(0, 1), (0, 1)]),
    "k5": (5, [(i, j) for i in range(5) for j in range(i+1, 5)]),
    "k33": (6, [(i, j) for i in range(3) for j in range(3, 6)]),
    "petersen": (10, [(i, (i+1) % 5) for i in range(5)]
                 + [(i, i+5) for i in range(5)]
                 + [(5+i, 5+(i+2) % 5) for i in range(5)]),
}

# Two marks in every column and every row draw a knot, verticals passing over.
TREFOIL = (5, 5, [(i, i) for i in range(5)]+[(i, (i+2) % 5) for i in range(5)])


def show(cube):
    for name, face in zip(("x down, y right", "x down, z right", "y down, z right"), cube):
        print(f"{name}  ({len(face)} by {len(face[0])})")
        print("\n".join(face), end="\n\n")
    print(len(positions(cube)), "legal positions")


def main(words):
    name = words[0] if words else "ring"
    if name == "ring":
        return two_combs(2, 2)
    if name == "utilities":
        return two_combs(3, 3)
    if name == "trefoil":
        return pocket_cube(*TREFOIL)
    if name.startswith("complete"):
        return complete(int(name[8:]))
    builder = (two_sided_cube if "two" in words else
               punch_card if "card" in words else pocket_cube)
    return graph_cube(*EXAMPLES[name], builder)


if __name__ == "__main__":
    show(main(sys.argv[1:]))
