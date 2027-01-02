"""Check the punched card tray in unit cubes, where one push is two cells long.

The written proof is research/universal/punched_card.md. The cube version is
described in research/universal/punched_card_review.md. For each random small
tray this program tries every placement of every part and every group of parts
that moves one cell along one axis, and compares the result with the rules
whose hole is punched. Parts never turn, so the bar stays level.

    python -B lab/check_punched_card.py          500 trays, about half a minute
    python -B lab/check_punched_card.py 2000 7   2000 trays, random seed 7
"""
import itertools
import random
import sys

STEPS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def one_piece(cells):
    cells = set(cells)
    if not cells:
        return False
    stack = [next(iter(cells))]
    seen = set(stack)
    while stack:
        x, y, z = stack.pop()
        for a, b, c in STEPS:
            cell = (x + a, y + b, z + c)
            if cell in cells and cell not in seen:
                seen.add(cell)
                stack.append(cell)
    return len(seen) == len(cells)


def tray(m, rules, on):
    """Sliders, bar, card, room and walls. A rule is (slider, lower place, allowed places)."""
    n, size, count = len(m), max(m, default=1), len(rules)
    row = [4 * size * i + 2 * size for i in range(n)]
    right, top = 3 * count + 1, 4 * size * n

    def pocket(j, i, d):
        who, low, allowed = rules[j]
        if i == who:
            return 2 * low <= d <= 2 * low + 2
        return d % 2 == 0 and d // 2 in allowed[i]

    sliders = []
    for i in range(n):
        cells = set()
        for d in range(-1, 2 * m[i]):
            y = row[i] - d
            for x in range(-1 - i, right + n - i + 1):
                j, r = divmod(x, 3)
                if not (0 <= j < count and r < 2 and pocket(j, i, d)):
                    cells.add((x, y, 0))
            if d % 2:
                for x in range(right + 1):
                    j, r = divmod(x, 3)
                    crossing = j < count and r == 0 and rules[j][0] == i and d == 2 * rules[j][1] + 1
                    if not crossing:
                        cells.add((x, y, 1))
        sliders.append(cells)
    bar = {(0, y, 2) for y in range(-1, top + 1)} | {(0, -1, 0), (0, -1, 1)}
    for y in row:
        bar |= {(0, y, 1), (0, y, 0), (1, y, 0)}
    span = range(-1 - n, right + 2 + n)
    card = {(x, -2, 0) for x in span}
    card |= {(x, -1, 0) for x in span if not (x % 3 == 0 and 0 <= x // 3 < count and on[x // 3])}
    room = {(x, y, 0) for x in span for y in (-2, -1)}
    room |= {(x, y, z) for x in range(right + 1) for y in range(-1, top + 1) for z in (1, 2, 3)}
    for i in range(n):
        room |= {(x, y, 0) for x in range(-1 - i, right + n - i + 1)
                 for y in range(row[i] - 2 * m[i] + 1, row[i] + 2 * m[i])}
    half = max(abs(v) for cell in room for v in cell) + 1
    walls = None
    if half < 22:
        box = itertools.product(range(-half, half + 1), repeat=3)
        walls = {cell for cell in box if cell not in room}
    return sliders + [bar, card], room, walls


def moved(cells, t):
    return frozenset((x + t[0], y + t[1], z + t[2]) for x, y, z in cells)


def places(cells, room):
    x, y, z = next(iter(cells))
    shifts = [(a - x, b - y, c - z) for a, b, c in room]
    return [(t, moved(cells, t)) for t in shifts if moved(cells, t) <= room]


def check(m, rules, on):
    """Raise AssertionError if the tray and its rules disagree. Return the number of arrangements."""
    n = len(m)
    parts, room, walls = tray(m, rules, on)
    assert all(one_piece(part) for part in parts), "a part falls apart"
    if walls is not None:
        assert one_piece(walls), "the walls fall apart"
        assert one_piece(c for c in walls if c[2] <= 0), "the base falls apart"
        assert one_piece(c for c in walls if c[2] >= 1), "the cover falls apart"
    options = [places(part, room) for part in parts]
    legal = []

    def fill(k, used, chosen):
        if k == len(parts):
            legal.append(tuple(chosen))
            return
        for t, cells in options[k]:
            if not cells & used:
                fill(k + 1, used | cells, chosen + [t])

    fill(0, frozenset(), [])
    known = set(legal)

    def read(a):
        return tuple(a[i][1] // 2 for i in range(n))

    positions = set(itertools.product(*[range(k) for k in m]))
    assert {read(a) for a in legal} == positions, "a position is missing or extra"
    wanted = set()
    for (who, low, allowed), punched in zip(rules, on):
        for x in positions if punched else ():
            if x[who] == low and all(i == who or x[i] in allowed[i] for i in range(n)):
                y = tuple(v + (i == who) for i, v in enumerate(x))
                wanted |= {(x, y), (y, x)}
    quiet, found = {a: [] for a in legal}, set()
    for a in legal:
        for step in STEPS:
            for group in range(1, 1 << len(parts)):
                b = tuple(tuple(v + s for v, s in zip(t, step)) if group >> k & 1 else t
                          for k, t in enumerate(a))
                if b in known:
                    if read(a) == read(b):
                        quiet[a].append(b)
                    else:
                        found.add((read(a), read(b)))
    assert found == wanted, ("moves differ", found ^ wanted)
    seen, classes = set(), 0
    for a in legal:
        if a in seen:
            continue
        classes += 1
        seen.add(a)
        stack = [a]
        while stack:
            for b in quiet[stack.pop()]:
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
    assert classes == len(positions), "a position splits into parts that cannot reach each other"
    return len(legal)


def draw(rng):
    n = rng.choice([0, 1, 1, 2, 2, 2, 3])
    m = tuple(rng.choice([1, 2, 3] if n < 3 else [1, 2]) for _ in range(n))
    able = [i for i in range(n) if m[i] > 1]
    rules = []
    for _ in range(rng.randint(0, 4 if n < 3 else 3) if able else 0):
        who = rng.choice(able)
        allowed = [{v for v in range(k) if rng.random() < .6} for k in m]
        rules.append((who, rng.randrange(m[who] - 1), allowed))
    return m, rules, [rng.random() < .7 for _ in rules]


def main():
    trays = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
    total = sum(check(*draw(rng)) for _ in range(trays))
    print(f"{trays} trays with {total} arrangements agree with their rules.")


if __name__ == "__main__":
    main()
