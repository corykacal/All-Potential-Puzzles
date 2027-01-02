"""Second look at "two gates on one bridge": the rule on seven switches from the picture of its
board, the walk around the loop, the search that excludes a double crossing on six switches, and the
list of all rules on five switches in which two walls cross and touch.

    python -B lab/curvature_rule_review.py
    python -B lab/curvature_rule_review.py --five     also print the list for five switches
"""
import sys
from itertools import combinations, permutations, product

TOP, MIDDLE, BOTTOM = '01100 01101 00101'.split(), '01110 01111 00111'.split(), '01010 01011 00011'.split()
BRIDGE = '00101 10101 10100 10000 10010 11010 01010'.split()           # from B to D
A, B, C, D = TOP[0], TOP[2], BOTTOM[2], BOTTOM[0]
ROWS = TOP + BRIDGE[1:-1] + BOTTOM                                     # gate x, from A to C
COLUMNS = [C, MIDDLE[2]] + BRIDGE + [MIDDLE[0], A]                     # gate y, from C to A


def seven_switches():
    """The settings as words.  Letter 5 is gate x and letter 6 is gate y."""
    places = set(TOP + MIDDLE + BOTTOM + BRIDGE)
    return ({w + '00' for w in places} | {w + '10' for w in ROWS} | {w + '01' for w in COLUMNS}
            | {A + '11', C + '11'})


def change(w, *switches):
    for i in switches:
        w = w[:i] + '10'[int(w[i])] + w[i + 1:]
    return w


def blocks(n, k):
    """All blocks of 2^k settings in which k switches vary."""
    for free in combinations(range(n), k):
        for fixed in product('01', repeat=n - k):
            rest = iter(fixed)
            word = ''.join('0' if i in free else next(rest) for i in range(n))
            yield free, [change(word, *s) for r in range(k + 1) for s in combinations(free, r)]


def corners(rule, n):
    return [(free, b) for free, b in blocks(n, 3) if sum(w in rule for w in b) == 7]


def cells(rule, n):
    """All cubes as sets of corners, by dimension."""
    out = []
    for k in range(n + 1):
        layer = [frozenset(b) for _, b in blocks(n, k) if all(w in rule for w in b)]
        if not layer:
            return out
        out.append(layer)
    return out


def shrink(rule, n):
    """Remove free faces with their cubes and then loose ends.  Returns what is left, by size."""
    left = {c for layer in cells(rule, n) for c in layer}
    going = True
    while going:
        going = False
        for c in sorted(left, key=len):
            if c not in left:
                continue
            over = [b for b in left if c < b]
            if len(over) == 1:
                left -= {c, over[0]}
                going = True
    return left


def turns(rule, n):
    """An integer for every directed step that adds up to zero around every square and to one around
    some loop.  Found by letting squares decide, so nothing about the board is put in."""
    start = min(rule)
    value, seen, todo = {}, {start}, [start]
    near = {w: [change(w, i) for i in range(n) if change(w, i) in rule] for w in rule}

    def put(a, b, x):
        value[a, b], value[b, a] = x, -x
    while todo:
        a = todo.pop(0)
        for b in near[a]:
            if b not in seen:
                seen.add(b)
                todo.append(b)
                put(a, b, 0)
    squares = [(b[0], b[1], b[3], b[2]) for _, b in blocks(n, 2) if all(w in rule for w in b)]
    free = 0
    while True:
        going = True
        while going:
            going = False
            for q in squares:
                e = [(q[k], q[(k + 1) % 4]) for k in range(4)]
                open_ = [x for x in e if x not in value]
                if len(open_) == 1:
                    a, b = open_[0]
                    put(a, b, -sum(value[x] for x in e if x != (a, b)))
                    going = True
        rest = [(a, b) for a in sorted(rule) for b in near[a] if (a, b) not in value]
        if not rest:
            break
        free += 1
        put(*rest[0], 1)
    assert all(sum(value[q[k], q[(k + 1) % 4]] for k in range(4)) == 0 for q in squares)
    return value, free


def lifted_wall(rule, n, switch, place, level, value):
    """All (setting with the switch at 0, level) next to one wall of the cover."""
    seen, todo = {(place, level)}, [(place, level)]
    while todo:
        w, h = todo.pop()
        for i in range(n):
            v = change(w, i)
            if i != switch and v in rule and change(v, switch) in rule:
                p = v, h + value[w, v]
                if p not in seen:
                    seen.add(p)
                    todo.append(p)
    return seen


def around():
    """Follow one wall of gate x through the cover.  For each of its places: the place, the level,
    and for every wall of gate y beside it the number of that wall and whether it crosses."""
    rule = seven_switches()
    value, free = turns(rule, 7)
    assert free == 1
    close = '00'
    h = [(A + close, 0)]
    for a, b in zip(ROWS, ROWS[1:]):
        h.append((b + close, h[-1][1] + value[a + close, b + close]))
    full = lifted_wall(rule, 7, 5, A + close, 0, value)
    assert {p for p in full if p[0][6] == '0'} == set(h)
    ks = {k: lifted_wall(rule, 7, 6, B + close, k, value) for k in range(-6, 7)}
    table = []
    for w, level in h:
        beside = [(k, change(w, 5, 6) in rule) for k in ks if (w, level) in ks[k]]
        table.append((w[:5], level, beside))
    return table


# ---------------------------------------------------------------- six switches

def fill(rule, cubes):
    """Add the eighth setting wherever seven of eight are present."""
    rule, going = set(rule), True
    while going:
        going = False
        for c in cubes:
            out = [w for w in c if w not in rule]
            if len(out) == 1:
                rule.add(out[0])
                going = True
    return rule


def six_switches():
    """Switches p q r s x y.  A double crossing with the least gap contains a board of nine settings,
    gate y open along its first column, gate x along its last row, both at the corner 1100, and a path
    back from 1111 to 0000 on which each gate can be open but not both.  Returns the number of partial
    paths and the complete ones."""
    cubes = [b for _, b in blocks(6, 3)]
    board = [a + b for a in ('00', '10', '11') for b in ('00', '10', '11')]
    first = [w + '00' for w in board] + ['000001', '100001', '110001', '110010', '111010', '111110',
                                         '110011', '000010', '111101']
    start = fill(first, cubes)
    found, tried, todo = [], 0, [(['1111'], start)]
    while todo:
        path, rule = todo.pop()
        tried += 1
        if any(w + '11' in rule for w in path + ['0000']):
            continue
        if path[-1] == '0000':
            found.append(path)
            continue
        for i in range(4):
            w = change(path[-1], i)
            if w not in path:
                todo.append((path + [w], fill(rule | {w + '00', w + '10', w + '01'}, cubes)))
    return tried, found


# ---------------------------------------------------------------- five switches

def five_switches():
    """All classes of connected rules on five switches without a seven-of-eight block in which two walls
    cross and touch.  A setting is a number below 32.  Up to symmetry the walls belong to switches 0 and 1
    and touch at setting 0, so 0, 1, 2 are allowed and 3 is not."""
    cubes = []
    for s in combinations(range(5), 3):
        a, b, c = (1 << i for i in s)
        for v in range(32):
            if not v & (a | b | c):
                cubes.append(sum(1 << (v | x) for x in (0, a, b, c, a | b, a | c, b | c, a | b | c)))

    def fill(r):
        going = True
        while going:
            going = False
            for m in cubes:
                if (r & m) != m and ((r & m) ^ m) & (((r & m) ^ m) - 1) == 0:
                    r |= m
                    going = True
        return r

    def wall(r, i):
        """Settings with switch i off next to the wall of switch i at setting 0."""
        seen, todo = {0}, [0]
        while todo:
            v = todo.pop()
            for j in range(5):
                w = v ^ 1 << j
                if j != i and w not in seen and r >> w & 1 and r >> (w | 1 << i) & 1:
                    seen.add(w)
                    todo.append(w)
        return seen

    start = fill(0b111)
    seen, todo, found = {start}, [start], set()
    while todo:
        r = todo.pop()
        h, k = wall(r, 0), wall(r, 1)
        crosses = [v for v in h & k if r >> (v | 3) & 1]
        if crosses:
            found.add(r)
            more = [1 << (v ^ 1 << j) for v in range(32) if r >> v & 1 for j in range(5)]
        else:
            more = [1 << w | 1 << (w | 1) for v in h for w in (v ^ 1 << j for j in range(1, 5))]
            more += [1 << w | 1 << (w | 2) for v in k for w in (v ^ 1 << j for j in (0, 2, 3, 4))]
        for m in more:
            if r & m != m:
                q = fill(r | m)
                if not q >> 3 & 1 and q not in seen:
                    seen.add(q)
                    todo.append(q)
    maps = []
    for p in permutations(range(5)):
        q = [sum((v >> i & 1) << p[i] for i in range(5)) for v in range(32)]
        maps += [[1 << (x ^ f) for x in q] for f in range(32)]
    classes, done = [], set()
    for r in sorted(found):
        if r not in done:
            places = [v for v in range(32) if r >> v & 1]
            done.update(sum(m[v] for v in places) for m in maps)
            classes.append(places)
    return classes, len(found), len(seen)


def main(five=False):
    rule = seven_switches()
    print(len(rule), 'settings')
    for start in range(0, len(rule), 10):
        print('  ', *sorted(rule)[start:start + 10])
    print('blocks with seven of eight:', len(corners(rule, 7)))
    left = shrink(rule, 7)
    print('left after shrinking: %d settings and %d steps' % (
        sum(len(c) == 1 for c in left), sum(len(c) == 2 for c in left)))
    print('one wall of gate x, place by place')
    for w, level, beside in around():
        print('  ', w, 'turn', level, *['%s wall %d of gate y' % ('crosses' if x else 'touches', k)
                                       for k, x in beside])
    tried, found = six_switches()
    print('six switches: %d partial paths, %d complete' % (tried, len(found)))
    if five:
        classes, _, _ = five_switches()
        print('five switches: %d classes with two walls that cross and touch' % len(classes))
        for places in classes:
            print('  ', *(''.join(str(v >> i & 1) for i in range(5)) for v in places))


if __name__ == '__main__':
    main('--five' in sys.argv[1:])
