"""Checks for puzzle_layers.py. Run `python -B lab/test_puzzle_layers.py`. Takes a few seconds."""

import itertools
import math
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import puzzle_layers as pl

KNOWN = {  # published numbers of positions
    "Rubik's Cube": 43252003274489856000,
    "Rubik's 2x2x2, with whole turns": 24 * 3674160,
    "Skewb": 3149280,
    "Pyraminx without tips": 933120,
    "Pyraminx with tips": 75582720,
    "15 puzzle, hole back home": math.factorial(15) // 2,
    "Wilson's seven places, hole back home": 120,
    "Lights Out 5x5": 2**23,
    "Rubik's Clock": 12**14,
    "Perfect shuffles of 12 cards": 2**6 * 120,
    "Perfect shuffles of 24 cards": 2**11 * 95040,
    "Mongean shuffles of 12 cards": 95040,
}
WIDTH = {"Rubik's Cube": 12, "Skewb": 6, "Rubik's Clock": 3, "Lights Out 5x5": 2}


def test_towers():
    for name, make in pl.PUZZLES:
        if name not in KNOWN:
            continue
        gens, n = make()
        parts = [f for _, f in pl.tower(gens, n)]
        size = pl.Group(gens, n).order()
        assert size == KNOWN[name], name
        assert math.prod(map(pl.size_of, parts)) == size, name
        assert pl.width(parts) == WIDTH.get(name, pl.width(parts)), name


def test_one_way():
    for n in range(2, 7):
        assert pl.latch_only(pl.slider(n, True)) and pl.latch_only(pl.slider(n, False))
        assert pl.needs_latch(pl.slider(n, False)) and not pl.needs_latch(pl.slider(n, True))
        assert pl.latch_only(pl.ratchet(n))
        wheel = [tuple((i + 1) % n for i in range(n))]
        assert pl.loop_lengths(wheel) == {d for d in range(1, n + 1) if n % d == 0}
        assert not pl.needs_latch(wheel)
    board, cells = pl.tilt_board(4, 3, {(0, 0), (1, 2), (3, 1)})
    assert pl.loop_lengths(board) == {1, 2}
    at = {c: i for i, c in enumerate(cells)}
    a, b = at[(0, 1)], at[(2, 0)]
    for letter in "RDLDLU":
        m = board["RLDU".index(letter)]
        a, b = m[a], m[b]
    assert (a, b) == (at[(2, 0)], at[(0, 1)])


def test_weights():
    """The counts really make every button one-to-one."""
    for a in itertools.product((None, 0, 1, 2), repeat=3):
        for b in itertools.product((None, 0, 1, 2), repeat=3):
            size = pl.weights([a, b])
            if size is None:
                continue
            for m in (a, b):
                for r in range(3):
                    assert sum(size[p] for p in range(3) if m[p] == r) <= size[r]


def test_names_forgotten():
    """Every connected reversible puzzle with up to four positions needs loops of length 1 and 2."""
    count = 0
    for n in (2, 3, 4):
        edges = list(itertools.combinations(range(n), 2))
        for bits in range(1, 1 << len(edges)):
            near = [[] for _ in range(n)]
            for i, (a, b) in enumerate(edges):
                if bits >> i & 1:
                    near[a].append(b)
                    near[b].append(a)
            seen, todo = {0}, [0]
            while todo:
                for y in near[todo.pop()]:
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
            if len(seen) < n:
                continue
            count += 1
            buttons, shows = pl.home_buttons(near)
            for x in range(len(shows)):
                assert {shows[m[x]] for m in buttons} == set(near[shows[x]])
            assert pl.loop_lengths(buttons) == {1, 2}
    assert count == 43


if __name__ == "__main__":
    for name, job in list(globals().items()):
        if name.startswith("test_"):
            job()
            print("ok", name)
