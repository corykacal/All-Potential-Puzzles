"""Blind Beacon. Search compact two-level mazes and emit source to stdout."""
from collections import deque
from itertools import product

if __package__:
    from .tilt_solid import scad
else:
    from tilt_solid import scad


def cell(i):
    return i % 3, (i//3) % 3, i//9


BOX = tuple(map(cell, range(18)))
BOARD = frozenset(map(cell, (0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 15)))
TARGET = cell(14)
COMMANDS = "XxYyZz"


def run(table, state):
    image = 0
    while state:
        bit = state & -state
        image |= table[bit.bit_length()-1]
        state -= bit
    return image


def solve(rooms, missed=False):
    """Map target cells to (one shortest script, number of shortest scripts)."""
    ids = {p: 1 << i for i, p in enumerate(sorted(rooms))}
    if len(ids) == 1:
        return {next(iter(ids)): ("", 1)}
    tables = []
    for j in range(6):
        line = []
        for p in ids:
            while True:
                q = list(p)
                q[j//2] += (-1 if j % 2 else 1)
                if tuple(q) not in ids:
                    break
                p = tuple(q)
            line.append(ids[p])
        tables.append(line)
    initial = sum(ids.values()), 0
    queue = deque([initial])
    records = {initial: ("", 1)}
    while queue:
        s, t = queue.popleft()
        word, count = records[s, t]
        for ch, table in zip(COMMANDS, tables):
            step = run(table, s), (run(table, t) | s) if missed else 0
            if step not in records:
                records[step] = word+ch, count
                queue.append(step)
            else:
                old, n = records[step]
                if len(old) == len(word)+1:
                    records[step] = old, n+count
    return {p: records[bit, bit if missed else 0] for p, bit in ids.items()
            if (bit, bit if missed else 0) in records}


def census():
    """Test every board up to the 16 axis symmetries, no scratch files."""
    changes = []
    for sx, sy, sz, swap in product(range(2), repeat=4):
        def turn(x, y, z):
            if swap:
                x, y = y, x
            return (2-x if sx else x, 2-y if sy else y, 1-z if sz else z)
        changes.append([1 << BOX.index(turn(*p)) for p in BOX])
    near = [sum(1 << j for j, q in enumerate(BOX)
                if sum(abs(a-b) for a, b in zip(p, q)) == 1) for p in BOX]
    seen = set()
    candidates = peak = winners = 0
    for mask in range(1, 1 << 18):
        if mask in seen:
            continue
        seen.update(run(change, mask) for change in changes)
        component = mask & -mask
        while component != (larger := component | (mask & run(near, component))):
            component = larger
        if component != mask:
            continue
        candidates += 1
        rooms = [p for j, p in enumerate(BOX) if mask >> j & 1]
        for word, count in solve(rooms).values():
            if count == 1 and len(set(word)) == 6:
                if len(word) > peak:
                    peak, winners = len(word), 0
                winners += len(word) == peak
    return len(seen), candidates, peak, winners


def source(slab=None, plate=None):
    return scad(BOARD, pitch=18, B=7, a=2, r=1.25, wall=2, slab=slab, plate=plate)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--census", action="store_true")
    mode.add_argument("--solid", action="store_true")
    mode.add_argument("--slab", type=int, choices=range(3))
    mode.add_argument("--plate", type=int, choices=range(4))
    options = parser.parse_args()
    if options.census:
        print("nonempty masks, connected representatives, peak, winning targets")
        print(census())
    elif options.solid or options.slab is not None or options.plate is not None:
        print(source(options.slab, options.plate))
    else:
        print("goal", TARGET)
        print("normal", solve(BOARD)[TARGET])
        print("one silent omission", solve(BOARD, missed=True)[TARGET])
