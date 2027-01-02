"""Tests of solve.py on published burrs and on cases worked by hand.

The four burrs come from Bill Cutler, A Computer Analysis of All 6-Piece
Burrs, table 12 (http://billcutlerpuzzles.com/tables/CA6PB/TABLE12.txt). A row
there fills the 32 inner places of the burr with the numbers 1 to 6 of the
pieces, or 0 for a hole, and gives the levels of the first two removals, the
number of assemblies and the number of solutions. Our numbers must be equal.

    python -B lab/apart/test_solve.py
"""
import itertools

from solve import Puzzle, assemblies, connected, read_layers, report

INNER = [(x, y, z) for z in range(1, 5) for y in range(4, 0, -1) for x in range(1, 5)
         if sum(v in (2, 3) for v in (x, y, z)) >= 2]
# name, code, length of the bars, levels, assemblies, solutions
BURRS = [
    ("Bill's Baffling Burr", "50541131042042220633042002226466", 6, [5, 1], 24, 1),
    ("The Piston Puzzle", "54551131143202226031140002226060", 6, [9, 3], 10, 1),
    ("Love's Dozen", "55550130540004551133440602226060", 6, [12, 3], 154, 90),
    ("Computer's Choice Unique-10", "54500530403350551133402022226466", 8, [10, 1], 7, 1),
]


def bars(length):
    """The six bars of 2 by 2 cubes, two along each axis."""
    extra = (length - 6)//2
    out = []
    for axis in range(3):
        for side in ((1, 2), (3, 4)):
            cells = []
            for a, u, w in itertools.product(range(-extra, 6 + extra), side, (2, 3)):
                c = [0, 0, 0]
                c[axis], c[(axis+1) % 3], c[(axis+2) % 3] = a, u, w
                cells.append(tuple(c))
            out.append(cells)
    return out


def burr(code, length):
    place = bars(length)
    own = {n: {c for c, ch in zip(INNER, code) if ch == n} for n in "123456"}
    fits = [[i for i, b in enumerate(place) if own[n] <= set(b)] for n in "123456"]
    for choice in itertools.product(*fits):
        if len(set(choice)) == 6:
            parts = {n: sorted(own[n] | (set(place[i]) - set(INNER))) for n, i in zip("123456", choice)}
            if all(connected(c) for c in parts.values()):
                break
    low = min(min(c) for b in place for c in b)
    lift = lambda cells: [tuple(v - low for v in c) for c in cells]
    full = {c for b in place for c in lift(b)}
    return {n: lift(c) for n, c in parts.items()}, sorted(full - set(lift(INNER))), sorted(lift(INNER))


def test_burrs():
    for name, code, length, levels, count, solved in BURRS:
        parts, must, may = burr(code, length)
        assert Puzzle(parts).levels()[0][:2] == levels, name
        ways = assemblies(parts, must, may)
        good = [w for w in ways if Puzzle(w).separable()]
        assert (len(ways), len(good)) == (count, solved), name
        assert max(Puzzle(w).first_level() for w in good) == levels[0], name
        print(name, "levels", levels, "assemblies", count, "solutions", solved)


def test_by_hand():
    # A cube beside a shaft: one step sideways, then up.
    parts, hollow = read_layers("FFFF\nFFFF\nFFFF\n\nFFFF\nFAoF\nFFFF\n\nFFFF\nFFoF\nFFFF")
    got = report(parts, hollow)
    assert got["levels"] == [2] and got["play"] == ["A +x 1", "A +z off"]
    # The same room without the shaft never opens.
    parts, _ = read_layers("FFFF\nFFFF\nFFFF\n\nFFFF\nFAoF\nFFFF\n\nFFFF\nFFFF\nFFFF")
    assert Puzzle(parts).first_level() is None and not Puzzle(parts).separable()
    # A well with three cubes on top of each other has one order.
    parts, _ = read_layers("FFF\nFFF\nFFF\n\nFFF\nFCF\nFFF\n\nFFF\nFBF\nFFF\n\nFFF\nFAF\nFFF")
    got = report(parts, core="F")
    assert got["off_sets"] == ["", "A", "AB", "ABC"] and got["levels"] == [1, 1, 1]
    # Two wells side by side leave the order free.
    parts, _ = read_layers("FFFFF\nFFFFF\nFFFFF\n\nFFFFF\nFAFBF\nFFFFF")
    assert report(parts, core="F")["off_sets"] == ["", "A", "B", "AB"]
    # A filled 3 by 3 by 3 cube that one part leaves like a drawer.
    parts, _ = read_layers("AAA\nAAA\nAAA\n\nBBB\nAAA\nBBB\n\nBBB\nBBB\nBBB")
    got = report(parts, count_assemblies=True)
    assert (got["arrangements"], got["levels"], got["assemblies"]) == (1, [1], 1)
    print("small cases worked by hand")


def test_false_twin():
    """research/puzzles/false_twin.md: this packing opens only as a pair against a pair."""
    code = "01120133002312230332113210221003"
    parts = {}
    for i, ch in enumerate(code):
        parts.setdefault(ch, []).append((i % 4, i//4 % 4, i//16))
    P = Puzzle(parts)
    assert P.separable() and P.orders() == 0
    assert all(bin(g).count("1") == 2 for g in P.exits(P.full)[1])
    print("False Twin opens only in pairs")


if __name__ == "__main__":
    test_by_hand()
    test_false_twin()
    test_burrs()
