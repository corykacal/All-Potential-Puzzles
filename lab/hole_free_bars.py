"""Sliding bars with rules between pairs and no loose wall.

See research/universal/hole_free_bars.md.

A machine is (sizes, rules). Bar i takes the positions 0, ..., sizes[i]-1.
rules[i, j] with i < j is the set of allowed pairs. A missing entry allows all.
"""

from itertools import combinations, product


def legal(machine):
    sizes, rules = machine
    return {p for p in product(*map(range, sizes))
            if all((p[i], p[j]) in rule for (i, j), rule in rules.items())}


def loose_cells(rows, columns, rule):
    """Closed cells that do not reach the rim through closed cells sharing sides."""
    wall = set(product(range(-1, rows+1), range(-1, columns+1)))-set(rule)
    stack = [(-1, -1)]
    wall.remove((-1, -1))
    while stack:
        r, c = stack.pop()
        for q in ((r-1, c), (r+1, c), (r, c-1), (r, c+1)):
            if q in wall:
                wall.remove(q)
                stack.append(q)
    return wall


def product_sets(cells):
    """Cover cells by products A x B inside the set, one for each different line.

    Lines or columns are used, whichever have fewer different patterns.
    """
    def patterns(first, second):
        lines, groups = {}, {}
        for cell in cells:
            lines.setdefault(cell[first], set()).add(cell[second])
        for line, row in lines.items():
            groups.setdefault(frozenset(row), set()).add(line)
        return groups
    by_row, by_column = patterns(0, 1), patterns(1, 0)
    if len(by_row) <= len(by_column):
        return [(lines, set(cells)) for cells, lines in by_row.items()]
    return [(set(cells), lines) for cells, lines in by_column.items()]


def attach_walls(machine):
    """Open every loose cell and replace the loose cells by hidden sliders.

    A slider at 0 keeps the first bar of its pair out of A. At 1 it keeps the
    second bar out of B.
    """
    sizes, rules = list(machine[0]), dict(machine[1])
    for (i, j), rule in list(rules.items()):
        loose = loose_cells(sizes[i], sizes[j], rule)
        for A, B in product_sets(loose):
            new = len(sizes)
            sizes.append(2)
            rules[i, new] = {(a, w) for a in range(sizes[i]) for w in (0, 1)
                             if w or a not in A}
            rules[j, new] = {(b, w) for b in range(sizes[j]) for w in (0, 1)
                             if not w or b not in B}
        rules[i, j] = set(rule) | loose
    return tuple(sizes), rules


STREETS = ((5, 5), {(0, 1): {(y, z) for y in range(5) for z in range(5)
                            if y % 2 == 0 or z % 2 == 0}})


def side_by_side(*machines):
    """Machines without any rule between them."""
    sizes, rules = (), {}
    for more, own in machines:
        n = len(sizes)
        sizes += tuple(more)
        rules.update({(i+n, j+n): rule for (i, j), rule in own.items()})
    return sizes, rules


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
