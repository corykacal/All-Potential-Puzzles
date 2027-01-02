"""Exact successful-word census for synchronized height tracks. See research/background/behavior.md."""

import argparse
from array import array
from collections import Counter
from itertools import combinations, product
from typing import NamedTuple


# (height, minimum turns, maximum turns, number of simultaneous tracks)
ROWS = ((4, 0, 4, 3), (5, 2, 4, 3), (5, 2, 4, 4), (6, 2, 4, 3))


def scores(height, lo, hi):
    """Turn tuples ordered by length, then lexicographically. () is straight."""
    for size in range(lo, hi + 1, 2):
        for turns in product(range(1, height), repeat=size):
            if all((a > b if i % 2 == 0 else a < b)
                   for i, (a, b) in enumerate(zip(turns, turns[1:]))):
                yield turns


class Machine(NamedTuple):
    # State 0 is the sink, state 1 the start. All other IDs follow BFS order.
    levels: tuple
    edges: tuple  # edges[s] contains the rise and fall successors
    goal: int
    distance: int


def explore(height, start, successors):
    """Determinize a track or form a product. A falsy successor means dead."""
    ids = {start: 1}
    queue = [None, start]
    levels = [-1, 0]
    edges = [(0, 0)]
    depths = [-1, 0]
    head = 1
    while head < len(queue):
        row = []
        for step, target in zip((1, -1), successors(queue[head], levels[head])):
            if not target:
                row.append(0)
                continue
            state = ids.setdefault(target, len(queue))
            if state == len(queue):
                queue.append(target)
                levels.append(levels[head] + step)
                depths.append(depths[head] + 1)
            row.append(state)
        edges.append(tuple(row))
        head += 1
    # Strict interior levels imply unique endpoints, even after revisiting H.
    goal = levels.index(height)
    return Machine(tuple(levels), tuple(edges), goal, depths[goal])


def track(height, turns):
    """Index masks retain every possible branch compatible with the prefix."""
    masks = [0] * (height + 1)
    level, bit = 0, 1
    masks[0] = bit
    for target in (*turns, height):
        while level != target:
            level += 1 if target > level else -1
            bit <<= 1
            masks[level] |= bit

    def advance(mask, h):
        neighbors = (mask << 1) | (mask >> 1)
        return (neighbors & masks[h + 1] if h < height else 0,
                neighbors & masks[h - 1] if h else 0)

    return explore(height, 1, advance)


def intersect(a, b):
    """Pair the reachable deterministic states and merge all dead products."""
    def advance(pair, _):
        u, d = a.edges[pair[0]]
        v, e = b.edges[pair[1]]
        return ((u, v) if u and v else None, (d, e) if d and e else None)

    return explore(a.levels[a.goal], (1, 1), advance)


def signature(machine):
    """Exact minimal table for equality in memory, without a lossy hash."""
    classes = machine.levels
    count = max(classes) + 2  # levels -1 through H
    while True:
        groups = {}
        refined = [groups.setdefault((c, classes[u], classes[d]), len(groups))
                   for c, (u, d) in zip(classes, machine.edges)]
        classes = refined
        if len(groups) == count:
            break
        count = len(groups)
    # Each class is numbered at its first occurrence in BFS order. This is
    # also the quotient BFS order, with the rejecting sink always reserved.
    table = array("I", [classes[machine.goal]])
    for c, (u, d) in zip(classes, machine.edges):
        if len(table) == 1 + 2 * c:
            table.extend((classes[u], classes[d]))
    return table.tobytes()


def witness(accepted, rejected=None):
    """Shortest successful record excluded by rejected, or None if contained."""
    # Track the rejected machine even after it enters its sink. Continue
    # beyond H as well, so this check uses the same language as signature().
    start = (1, int(rejected is not None))
    queue = [(*start, ())]
    seen = {start}
    for a, b, prefix in queue:
        if a == accepted.goal and (rejected is None or b != rejected.goal):
            return prefix
        other = rejected.edges[b] if rejected is not None else (0, 0)
        for u, v in zip(accepted.edges[a], other):
            if u and (u, v) not in seen:
                queue.append((u, v, prefix + (accepted.levels[u],)))
                seen.add((u, v))
    return None


class Counts(NamedTuple):
    sets: int
    languages: int
    strict: int
    redundant: int
    hidden: int
    multiplicity: int
    max_distance: int
    languages_at_max: int
    max_states: int


def census(height, lo, hi, size, examples=None):
    """Keep proper substack machines and one exact key per distinct language."""
    singles = {score: track(height, score) for score in scores(height, lo, hi)}
    stacks = {(s,): m for s, m in singles.items()}
    for width in range(2, size):
        stacks = {parts: intersect(stacks[parts[:-1]], singles[parts[-1]])
                  for parts in combinations(singles, width)}
    keys = {parts: signature(m) for parts, m in stacks.items()}
    frequencies = Counter()
    strict = redundant = hidden = maximum = at_max = states = 0
    for parts in combinations(singles, size):
        full = intersect(stacks[parts[:-1]], singles[parts[-1]])
        key = signature(full)
        d = full.distance
        if d > maximum:
            maximum, at_max = d, 0
        if d == maximum and key not in frequencies:
            at_max += 1
        frequencies[key] += 1
        states = max(states, len(full.edges))
        removed = [parts[:i] + parts[i + 1:] for i in range(size)]
        if all(stacks[sub].distance < d for sub in removed):
            strict += 1
        elif any(keys[sub] == key for sub in removed):
            redundant += 1
        else:
            hidden += 1
            if examples is not None:
                differences = [(stacks[sub].distance, witness(stacks[sub], full)) for sub in removed]
                examples.append((parts, witness(full), differences))
    return Counts(sum(frequencies.values()), len(frequencies), strict, redundant,
                  hidden, max(frequencies.values()), maximum, at_max, states)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="run all four rows instead of H=4")
    parser.add_argument("--examples", action="store_true", help="print shortest hidden witnesses")
    args = parser.parse_args()
    print("H lo hi size", *Counts._fields)
    for row in ROWS if args.full else ROWS[:1]:
        examples = [] if args.examples else None
        print(*row, *census(*row, examples=examples), flush=True)
        for parts, word, differences in examples or []:
            def digits(values):
                return "".join(map(str, values))

            print(" / ".join(map(digits, parts)), "D", len(word), digits(word))
            for score, (d, diff) in zip(parts, differences):
                print("  remove", digits(score), "D", d, "first difference", len(diff), digits(diff))


if __name__ == "__main__":
    main()
