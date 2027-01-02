"""Sliding bars with pair rules and no loose wall. The faces of research/universal/hole_free.md with more bars.

A machine is (sizes, rules). Bar i takes the positions 0, ..., sizes[i]-1.
rules[i, j] with i < j is the set of allowed pairs. A missing entry allows all.
"""

from itertools import combinations, product


def legal(machine):
    sizes, rules = machine
    return {p for p in product(*map(range, sizes))
            if all((p[i], p[j]) in rule for (i, j), rule in rules.items())}


def loose_cells(rows, columns, rule):
    """Groups of closed cells that do not reach the rim, corner contact included."""
    wall = set(product(range(-1, rows+1), range(-1, columns+1)))-set(rule)
    groups = []
    while wall:
        group, stack = set(), [wall.pop()]
        while stack:
            r, c = stack.pop()
            group.add((r, c))
            for q in product((r-1, r, r+1), (c-1, c, c+1)):
                if q in wall:
                    wall.remove(q)
                    stack.append(q)
        if (-1, -1) not in group:
            groups.append(group)
    return groups


def rectangles(cells):
    """Cover a set of cells by full rectangles inside it, greedily."""
    left, out = set(cells), []
    while left:
        r, c = min(left)
        width = 1
        while (r, c+width) in cells:
            width += 1
        height = 1
        while all((r+height, c+k) in cells for k in range(width)):
            height += 1
        box = (range(r, r+height), range(c, c+width))
        out.append(box)
        left -= set(product(*box))
    return out


def hide_islands(machine):
    """Open every loose wall piece and guard it with new two-position bars.

    A bar at 0 keeps the first bar of the pair out of the rectangle's rows, a
    bar at 1 keeps the second bar out of its columns.
    """
    sizes, rules = list(machine[0]), dict(machine[1])
    for (i, j), rule in list(rules.items()):
        loose = set().union(*loose_cells(sizes[i], sizes[j], rule))
        for rows, columns in rectangles(loose):
            new = len(sizes)
            sizes.append(2)
            rules[i, new] = {(a, w) for a in range(sizes[i]) for w in (0, 1)
                             if w or a not in rows}
            rules[j, new] = {(b, w) for b in range(sizes[j]) for w in (0, 1)
                             if not w or b not in columns}
        rules[i, j] = set(rule) | loose
    return tuple(sizes), rules


def ring_bars(d, missing=()):
    """Three bars per generator. Generators commute unless the pair is missing.

    Bars 3i, 3i+1, 3i+2 are the coordinates x, y, z of a 2 by 3 by 3 ring cube.
    A missing pair adds the rule that one of the two y coordinates is 0.
    """
    sizes, rules = (2, 3, 3)*d, {}
    for i in range(d):
        rules[3*i, 3*i+1] = {(x, y) for x in range(2) for y in range(3) if x == 0 or y != 1}
        rules[3*i, 3*i+2] = {(x, z) for x in range(2) for z in range(3) if x == 1 or z != 1}
    for i, j in missing:
        i, j = sorted((i, j))
        rules[3*i+1, 3*j+1] = {(a, b) for a in range(3) for b in range(3) if a == 0 or b == 0}
    return sizes, rules


def all_pairs(machine):
    """Every pair of bars with its allowed set, free pairs included."""
    sizes, rules = machine
    for i, j in combinations(range(len(sizes)), 2):
        yield i, j, rules.get((i, j), set(product(range(sizes[i]), range(sizes[j]))))
