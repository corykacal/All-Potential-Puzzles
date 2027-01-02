"""Smallest colored machine with a self-inverse permutation per letter.

Use compile_ball(letters, colors) for a complete dictionary of reduced words,
through(rule, h) for a finite rule on reduced words, and global_cover(rule)
to test all radii at once. See research/boards/flip_colors.md.
"""
from collections import Counter, defaultdict

if __package__:
    from .delay_colors import Machine
else:
    from delay_colors import Machine


def _tree(k, h):
    """Neighbors in breadth-first order, last layer needs no outward entries."""
    if type(h) is not int or h < 0:
        raise ValueError("Need a nonnegative integer radius")
    # Each vertex other than zero stores (parent, incoming letter index).
    parent, ends = [(-1, -1)], [1]
    adjacent = []
    for _ in range(h):
        for v in range(len(adjacent), len(parent)):
            p, last = parent[v]
            row = []
            for a in range(k):
                if a == last:
                    row.append(p)
                else:
                    row.append(len(parent))
                    parent.append((v, a))
            adjacent.append(row)
        ends.append(len(parent))
        if ends[-1] == ends[-2]:
            break
    return parent, ends, adjacent


def _first(keys):
    first = {}
    return [first.setdefault(x, i) for i, x in enumerate(keys)]


def _fold(letters, values, ends, adjacent):
    # At depth d the available radius is h-d. Store the first equivalent vertex.
    levels = [_first(values)]
    for n in reversed(ends[:-1]):
        finer = levels[-1]
        levels.append(_first((values[q], *(finer[j] for j in adjacent[q]))
                             for q in range(n)))

    slots = [0]
    rows = [[] for _ in letters]
    for coarse in reversed(levels[:-1]):
        old = slots
        slots = [coarse[p] for p in old]
        extra = defaultdict(list)
        for a, row in enumerate(rows):
            # A paired request consumes two old endpoints. Previously installed
            # pairs remain legal under coarsening and are left in place.
            row.extend([-1]*(len(old)-len(row)))
            waiting = defaultdict(list)
            for i, p in enumerate(old):
                if row[i] >= 0:
                    continue
                u, v = slots[i], coarse[adjacent[p][a]]
                if u == v:
                    row[i] = i
                elif waiting[v, u]:
                    j = waiting[v, u].pop()
                    row[i], row[j] = j, i
                else:
                    waiting[u, v].append(i)
            # Surplus for a given destination can reuse new slots across letters.
            used = Counter()
            for (_, v), pending in waiting.items():
                for i in pending:
                    if used[v] == len(extra[v]):
                        extra[v].append(len(slots))
                        slots.append(v)
                    j = extra[v][used[v]]
                    used[v] += 1
                    row.extend([-1]*(j+1-len(row)))
                    row[i], row[j] = j, i
    for row in rows:
        row.extend([-1]*(len(slots)-len(row)))
        for i, x in enumerate(row):
            if x < 0:
                row[i] = i
    return Machine(tuple(values[p] for p in slots), dict(zip(letters, rows)))


def through(rule, horizon):
    """Read the given deterministic machine only on reduced words."""
    letters = tuple(rule.rows)
    parent, ends, adjacent = _tree(len(letters), horizon)
    states = [rule.start]
    for p, a in parent[1:]:
        states.append(rule.rows[letters[a]][states[p]])
    return _fold(letters, [rule.colors[q] for q in states], ends, adjacent)


def compile_ball(letters, colors):
    """Every reduced word through the longest supplied word needs a color."""
    letters = tuple(letters)
    table = {tuple(w): c for w, c in colors.items()}
    if len(set(letters)) != len(letters) or not table or len(table) != len(colors):
        raise ValueError("Need distinct letters and a nonempty table of distinct words")
    h = max(map(len, table))
    expected, layer = 1, len(letters)
    for _ in range(h):
        expected += layer
        if expected > len(table):
            raise ValueError("Incomplete ball")
        layer *= len(letters)-1
        if not layer:
            break
    parent, ends, adjacent = _tree(len(letters), h)
    words = [()]
    for p, a in parent[1:]:
        words.append(words[p]+(letters[a],))
    if len(words) != len(table) or any(w not in table for w in words):
        raise ValueError("Expected all and only reduced words through the radius")
    return _fold(letters, [table[w] for w in words], ends, adjacent)


def global_cover(rule):
    """Return the minimum exact flip machine, or None if sizes are unbounded."""
    letters = tuple(rule.rows)
    k = len(letters)
    if k < 2:
        return through(rule, 1)

    # Collect reachable outward cone states (incoming letter, rule state).
    moves = list(rule.rows.values())
    cones = [(a, row[rule.start]) for a, row in enumerate(moves)]
    index = {node: j for j, node in enumerate(cones)}
    links = []
    for blocked, q in cones:
        children = []
        for a, row in enumerate(moves):
            if a == blocked:
                children.append(-1)
                continue
            nxt = (a, row[q])
            if nxt not in index:
                index[nxt] = len(cones)
                cones.append(nxt)
            children.append(index[nxt])
        links.append(children)

    # A missing direction (-1) distinguishes which edge the cone excludes.
    classes = [0]*len(cones)
    while True:
        shapes = [(rule.colors[q], tuple(classes[j] if j >= 0 else -1 for j in link))
                  for (_, q), link in zip(cones, links)]
        new = _first(shapes)
        if new == classes:
            break
        classes = new
    by_shape = dict(zip(shapes, classes))

    # Move the root. The cone left behind must occur among outward cone types.
    root = (rule.colors[rule.start], tuple(classes[:k]))
    full = [root]
    seen = {root: 0}
    rows = {a: [] for a in letters}
    for color, around in full:
        for i, a in enumerate(letters):
            back = by_shape.get((color, around[:i]+(-1,)+around[i+1:]))
            if back is None:
                return None
            c, parts = shapes[around[i]]
            target = (c, parts[:i]+(back,)+parts[i+1:])
            if target not in seen:
                seen[target] = len(full)
                full.append(target)
            rows[a].append(seen[target])
    return Machine(tuple(c for c, _ in full), rows)


def home(letters):
    """Green exactly at the empty reduced word."""
    return Machine(('green', 'red'), {a: (1, 1) for a in letters})


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('radius', type=int)
    parser.add_argument('--letters', default='abc')
    args = parser.parse_args()
    device = through(home(args.letters), args.radius)
    print(len(device.colors), 'slots, starting at 0')
    for a, row in device.rows.items():
        print(a, [(i, j) for i, j in enumerate(row) if i < j])
