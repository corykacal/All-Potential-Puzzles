"""Check lab/tilt_table.py against all small mazes, without using the theorem."""
import os
import random
import sys
from itertools import combinations, permutations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tilt_table as tt


def accepted(table):
    try:
        place, walls = tt.build(table)
    except tt.NoMaze:
        return False
    assert tt.read_table(place, walls) == {s: list(t) for s, t in table.items()}
    return True


def all_mazes(n):
    """Tables of n places in all mazes with n by n cells."""
    cells = list(product(range(n), repeat=2))
    frame = {(x, y, "side") for x in (-1, n - 1) for y in range(n)}
    frame |= {(x, y, "top") for y in (-1, n - 1) for x in range(n)}
    inner = [(x, y, "side") for x in range(n - 1) for y in range(n)]
    inner += [(x, y, "top") for x in range(n) for y in range(n - 1)]
    found = set()
    for bits in product((0, 1), repeat=len(inner)):
        walls = frame | {w for w, b in zip(inner, bits) if b}
        to = {c: [tt.roll(walls, c, d) for d in range(4)] for c in cells}
        for some in combinations(cells, n):
            if all(q in some for c in some for q in to[c]):
                for order in permutations(some):
                    at = {c: i for i, c in enumerate(order)}
                    found.add(tuple(tuple(at[q] for q in to[c]) for c in order))
    return found


def all_maps(n):
    """Tables that the program accepts, among all quadruples of maps."""
    maps = list(product(range(n), repeat=n))
    return {t for q in product(maps, repeat=4) for t in [tuple(zip(*q))]
            if accepted(dict(enumerate(t)))}


def all_placements(n):
    """Tables of n places at all cells of an n by n grid. Walls stand where the table needs them.
    Only the order of the coordinates matters, so a larger grid gives no further table."""
    one = list(tt.axes(n))
    found = set()
    sides = {}

    def possible(along, across):
        key = along, across
        if key not in sides:
            sides[key] = []
            for k, (lo, hi) in enumerate(one):
                walls = {(across[s], along[s] - 1) for s in range(n) if lo[s] == s}
                walls |= {(across[s], along[s]) for s in range(n) if hi[s] == s}
                for s in range(n):
                    line, a = across[s], along[s]
                    while (line, a - 1) not in walls and a >= 0:
                        a -= 1
                    b = along[s]
                    while (line, b) not in walls and b < n:
                        b += 1
                    if (line, a) != (across[lo[s]], along[lo[s]]) or (line, b) != (
                            across[hi[s]], along[hi[s]]):
                        break
                else:
                    sides[key].append(k)
        return sides[key]

    for spots in permutations(product(range(n), repeat=2), n):
        xs, ys = zip(*spots)
        found.update(product(possible(xs, ys), possible(ys, xs)))
    good = set()
    for (i, h), (j, v) in product(enumerate(one), repeat=2):
        # v is (down, up)
        if accepted({s: (h[0][s], h[1][s], v[1][s], v[0][s]) for s in range(n)}):
            good.add((i, j))
    return found, good


def circles(n):
    """Tables with the laws, no two places in the same row and column, and two different ends in
    each row and column with more than one place, that still have no maze."""
    one = [(lo, hi) for lo, hi in tt.axes(n)
           if all(lo[s] != hi[s] or lo.count(lo[s]) == 1 for s in range(n))]
    tables = ({s: (h[0][s], h[1][s], v[0][s], v[1][s]) for s in range(n)}
              for h, v in product(one, repeat=2))
    return sum(len({(q[0], q[2]) for q in t.values()}) == n and not accepted(t) for t in tables)


def main():
    for n in (1, 2):
        assert all_mazes(n) == all_maps(n)
    for n in (2, 3, 4):
        found, good = all_placements(n)
        assert found == good
        print(n, "places:", len(good), "tables, program and search agree")
    three = all_mazes(3)
    assert len(three) == len(all_placements(3)[1]) == tt.count(3)[1]
    assert not accepted(tt.TWIST) and accepted(tt.EXAMPLE)
    bad = [circles(n) for n in (1, 2, 3, 4)]
    print("circles between different columns or rows, 1 to 4 places:", bad)
    assert bad[:3] == [0, 0, 0] and bad[3] > 0
    # Larger tables that come from random mazes are accepted.
    rng = random.Random(1)
    for _ in range(200):
        w = 7
        walls = {(x, y, "side") for x in (-1, w - 1) for y in range(w)}
        walls |= {(x, y, "top") for y in (-1, w - 1) for x in range(w)}
        walls |= {(rng.randrange(w), rng.randrange(w), rng.choice(("side", "top")))
                  for _ in range(25)}
        place = {c: c for c in product(range(w), repeat=2)}
        assert accepted(tt.read_table(place, walls))
    print("ok")


if __name__ == "__main__":
    main()
