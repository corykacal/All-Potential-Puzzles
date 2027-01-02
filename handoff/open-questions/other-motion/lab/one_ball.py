"""A flat tray in which one rolling ball plays a given finite puzzle.

The layout is the one of proofs/OneBall.lean. Run `python -B lab/one_ball.py` to see a small tray.
"""
from collections import deque

TILTS = {"left": (-1, 0), "right": (1, 0), "down": (0, -1), "up": (0, 1)}


def tray(n, moves):
    """Open cells of the tray for the positions 0 to n - 1. `moves` holds pairs (p, q)."""
    cells = set()

    def row(x, end, y):
        cells.update((a, y) for a in range(x, end + 1))

    def column(x, y, end):
        cells.update((x, b) for b in range(y, end + 1))

    for q in range(n):
        column(6 * q + 2, -2 - 2 * q, 6 * n - 2 - 2 * q)        # the shaft that leads to q
        row(-2 - 2 * q, 6 * q + 2, 6 * n - 2 - 2 * q)           # from its top to the left
        column(-2 - 2 * q, 4 * q + 1, 6 * n - 2 - 2 * q)        # down to the lane of q
        row(6 * q + 2, 8 * n - 2 - 2 * q, -2 - 2 * q)           # from its foot to the right
        column(8 * n - 2 - 2 * q, -2 - 2 * q, 4 * q + 1)        # up to the lane of q
        row(-2 - 2 * q, 0, 4 * q + 1)                       # start of the lane
        row(6 * n - 2, 8 * n - 2 - 2 * q, 4 * q + 1)        # end of the lane
        for i in range(n):
            column(6 * i, 4 * q, 4 * q + 2)
            row(6 * i, 6 * i + 4, 4 * q)
            row(6 * i + 4, 6 * i + 4, 4 * q + 1)
            if i + 1 < n:
                row(6 * i + 4, 6 * i + 6, 4 * q + 1)
            if (q, i) in moves:
                cells.add((6 * i + 1, 4 * q + 2))       # the door from q to i
    return cells


def roll(cells, cell, tilt):
    x, y = cell
    dx, dy = TILTS[tilt]
    while (x + dx, y + dy) in cells:
        x, y = x + dx, y + dy
    return x, y


def look(n, cell):
    """The position that a resting place shows. It depends on the height alone."""
    y = cell[1]
    return (-2 - y) // 2 if y < 0 else y // 4 if y < 4 * n else (6 * n - 2 - y) // 2


def landings(cells):
    return {roll(cells, c, t) for c in cells for t in TILTS if roll(cells, c, t) != c}


def longest_wait(n, moves):
    """Check the tray against the puzzle. Return the most tilts that one move can need."""
    cells = tray(n, moves)
    states = landings(cells)
    assert {look(n, s) for s in states} == set(range(n))
    worst = 0
    for s in states:
        here, far, queue, first = look(n, s), {s: 0}, deque([s]), {}
        while queue:
            a = queue.popleft()
            for t in TILTS:
                b = roll(cells, a, t)
                assert b in states
                if look(n, b) != here:
                    first.setdefault(look(n, b), far[a] + 1)
                elif b not in far:
                    far[b] = far[a] + 1
                    queue.append(b)
        assert set(first) == {q for p, q in moves if p == here}, (n, moves, s)
        worst = max([worst, *first.values()])
    return worst


def draw(n, moves):
    cells, stops = tray(n, moves), landings(tray(n, moves))
    return "\n".join("".join(
        str(look(n, (x, y))) if (x, y) in stops else " " if (x, y) in cells else "#"
        for x in range(-1 - 2 * n, 8 * n)) for y in range(6 * n - 1, -2 - 2 * n, -1))


if __name__ == "__main__":
    example = {(0, 1), (1, 2), (2, 0), (1, 0)}
    print(draw(3, example))
    print("most tilts for one move:", longest_wait(3, example))
