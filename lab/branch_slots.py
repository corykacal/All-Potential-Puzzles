"""Reversible branch compiler for research/boards/branch_slots.md (0-based visible states).

For k commands and n states the default is the sharp universal width min(n,k+1).
For smaller widths supply a budget to rule out all plates through that many seats.
"""
from dataclasses import dataclass


def validate(rows):
    rows = tuple(tuple(row) for row in rows)
    if not rows or not rows[0]:
        raise ValueError('need states and commands')
    n = len(rows[0])
    for row in rows:
        if len(row) != n or any(v is not None and (type(v) is not int or not 0 <= v < n)
                                for v in row):
            raise ValueError('a row requires one target state or None per source')
    return rows


def widths(k, b):
    result = (b,)*k if type(b) is int else tuple(b)
    if len(result) != k or any(type(v) is not int or v < 1 for v in result):
        raise ValueError('one positive width per command')
    return result


def worst(n, k, b):
    """Maximum minimum seats. None means some tables have no finite realization."""
    from fractions import Fraction
    from math import lcm
    if min(n, k) < 1:
        raise ValueError('positive n and k required')
    tight = sorted(widths(k, b))[:n]
    slope = sum(Fraction(1, v) for v in tight)
    if slope >= 1:
        return lcm(*tight) if slope == 1 and len(tight) == n else None
    total = n
    while True:
        need = n + sum((total-1)//v for v in tight)
        if need == total:
            return total
        total = need


@dataclass(frozen=True)
class Kit:
    visible: tuple
    branches: tuple

    def tracks(self):
        """Translate the physical branch maps to 1-based shared-plate tracks."""
        if __package__:
            from .lane_plate import compile_tracks
        else:
            from lane_plate import compile_tracks
        return compile_tracks(tuple(tuple(None if x is None else x+1 for x in row)
                                    for command in self.branches for row in command))


def compile_kit(rows, b=None, budget=None):
    rows = validate(rows)
    n, k = len(rows[0]), len(rows)
    if b is None:
        b = min(n, k+1)
    limits = widths(k, b)
    cap = worst(n, k, limits)
    if budget is None and cap is None:
        raise ValueError('supply a seat budget below universal width')
    if budget is None:
        budget = cap
    mult = [1]*n
    while sum(mult) <= budget:
        need = [1]*n
        for row, width in zip(rows, limits):
            load = [0]*n
            for i, target in enumerate(row):
                if target is not None:
                    load[target] += mult[i]
            for j, value in enumerate(load):
                need[j] = max(need[j], (value+width-1)//width)
        if need == mult:
            break
        mult = need
    else:
        return None

    visible = tuple(i for i, count in enumerate(mult) for _ in range(count))
    seats = [[] for _ in range(n)]
    for s, i in enumerate(visible):
        seats[i].append(s)
    commands = []
    for row, width in zip(rows, limits):
        branches = [[None]*len(visible) for _ in range(width)]
        used = [0]*n
        for s, v in enumerate(visible):
            w = row[v]
            if w is not None:
                target, branch = divmod(used[w], width)
                branches[branch][s] = seats[w][target]
                used[w] += 1
        commands.append(tuple(map(tuple, branches)))
    return Kit(visible, tuple(commands))


if __name__ == '__main__':
    rows = ((0,)*4, (1,)*4)
    for width in (2, 3, 4, (2, 3)):
        kit = compile_kit(rows, width, budget=32)
        print(width, 'branches', 'no solution within 32 seats' if kit is None else
              f'{kit.visible}, {len(kit.tracks())} segments')
