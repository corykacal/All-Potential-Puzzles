"""Tests for lab/tilt_rods.py. Run `python -B lab/test_tilt_rods.py`."""
import os
import sys
from itertools import combinations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tilt_rods import (AXIS, CORNER, HOME_WORD, SQUARE, SQUARE_LOADS, TURN, Hourglass, Solids, distances,
                       exchange, frees, homes, puzzles, shortest, square_region)


def test_square():
    assert [len(shortest([(SQUARE, k)], AXIS)) for k in range(3)] == [2, 2, 4]
    assert [len(shortest([(SQUARE, k)], CORNER)) for k in range(3)] == [1, 1, 2]
    for a, b in combinations(range(3), 2):
        assert shortest([(SQUARE, a), (SQUARE, b)], AXIS + CORNER) is None
    assert frees([SQUARE], 2, TURN[:2]) and frees([SQUARE], 0, TURN[:3]) and frees([SQUARE], 1, TURN)
    assert all(frees([homes(c)], x, HOME_WORD[x]) for c in combinations(range(4), 3) for x in c)


def test_hourglass():
    for g, legal in puzzles(2, 4):
        for x in legal:
            assert g.free_play(x) == {y: 4 * k for y, k in distances(2, g.legal, x).items()}
            for rods in product(*(g.free(z, [4 * b for b in x]) for z in g.patterns)):
                for v in range(2):
                    assert g.turn(x, rods, v) == g.legal(x[:v] + (not x[v],) + x[v + 1:])


def test_solids():
    """The unit cubes leave exactly the places of the table, and no part can slip sideways. Every
    part is one piece."""
    for n, patterns in ((1, []), (1, [(True,)]), (2, [(True, False), (None, True)]), (3, [(True, False, True)])):
        g = Hourglass(n, patterns)
        s, places = Solids(g), list(product(range(-1, n + 1), range(-1, 3)))
        assert all(s.one_piece(c) for c in [s.plate(i) for i in range(n)] + [s.rod(r) for r in range(s.m)])
        for t in product(range(-1, 6), repeat=n):
            for rods in product(places, repeat=len(patterns)):
                table = all(0 <= a <= 4 for a in t) and all(w in g.free(z, t) for z, w in zip(patterns, rods))
                here = [(0, a, 0) for a in t], [(p, 0, q) for p, q in rods]
                assert table == s.fits(*here)
                if not table:
                    continue
                for i, d in product(range(n), ((1, 0), (-1, 0), (0, 1), (0, -1))):
                    assert not s.fits(here[0][:i] + [(d[0], t[i], d[1])] + here[0][i + 1:], here[1])
                for r, e in product(range(len(rods)), (1, -1)):
                    assert not s.fits(here[0], here[1][:r] + [(rods[r][0], e, rods[r][1])] + here[1][r + 1:])


def test_slopes():
    k = 4
    for a, b, c in product(range(k + 1), repeat=3):
        here = square_region((a, b, c), k)
        assert bool(here) == (a + b + 2 * c <= 3 * k)
        for lift in ((a + 1, b, c), (a, b + 1, c), (a, b, c + 1)):
            if max(lift) <= k and square_region(lift, k):
                there = square_region(lift, k)
                assert all(any(abs(u - p) <= 1 and abs(v - q) <= 1 for p, q in there) for u, v in here)
    assert [bool(exchange(rise)) for rise in range(1, 7)] == [False] * 4 + [True] * 2
    assert SQUARE_LOADS[3] == ((1, 1, 2), 3)


if __name__ == "__main__":
    for name, test in list(globals().items()):
        if name.startswith("test_"):
            test()
            print("ok", name)
