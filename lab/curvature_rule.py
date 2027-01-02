"""Machines without hidden loops for rules whose complex has no positive curvature.

A rule on n switches is a set of settings.  A setting is a number, switch i is the bit 2**i.
On the command line and in the printout switch 0 is the leftmost letter of a word.

The constructor serves every rule without a Borromean corner whose move graph falls into median
pieces (each piece of the complex can be shrunk to a point).

    python -B lab/curvature_rule.py                      the rule on seven switches
    python -B lab/curvature_rule.py --allow 000 100 110  a machine for the given rule
"""
import argparse
from itertools import combinations


# ---------------------------------------------------------------- rules

def corner(n, rule):
    """A Borromean corner as (setting opposite the missing one, three switches), or None."""
    rule = set(rule)
    for v in sorted(rule):
        free = [i for i in range(n) if v ^ 1 << i in rule]
        for i, j, k in combinations(free, 3):
            a, b, c = 1 << i, 1 << j, 1 << k
            if v ^ a ^ b in rule and v ^ a ^ c in rule and v ^ b ^ c in rule \
                    and v ^ a ^ b ^ c not in rule:
                return v, (i, j, k)
    return None


def flood(start, neighbours):
    seen, todo = {start}, [start]
    while todo:
        for w in neighbours(todo.pop()):
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen


def pieces(items, neighbours):
    """Connected pieces of a set, in a fixed order."""
    left, out = set(items), []
    for v in sorted(left):
        if v in left:
            part = flood(v, lambda u: (w for w in neighbours(u) if w in left))
            out.append(frozenset(part))
            left -= part
    return out


def steps(n, rule):
    return lambda v: (v ^ 1 << i for i in range(n) if v ^ 1 << i in rule)


def regions(n, rule, i):
    """Pieces of the rule while switch i is not touched."""
    rule = set(rule)
    return pieces(rule, lambda v: (v ^ 1 << j for j in range(n) if j != i and v ^ 1 << j in rule))


def walls(n, rule, i):
    """Pieces of the set of settings at which switch i can be changed, both ends included."""
    rule = set(rule)
    free = {v for v in rule if v ^ 1 << i in rule}
    return pieces(free, steps(n, free))


def median_pieces(n, rule):
    """Is every piece of the move graph a median graph?  Equivalent to: no corner, no loop."""
    rule = set(rule)
    for piece in pieces(rule, steps(n, rule)):
        dist = {}
        for v in piece:
            d, layer = {v: 0}, [v]
            while layer:
                nxt = []
                for a in layer:
                    for b in steps(n, piece)(a):
                        if b not in d:
                            d[b] = d[a] + 1
                            nxt.append(b)
                layer = nxt
            dist[v] = d
        for a, b, c in combinations(sorted(piece), 3):
            if sum(all(dist[p][x] + dist[x][q] == dist[p][q] for p, q in ((a, b), (a, c), (b, c)))
                   for x in piece) != 1:
                return False
    return True


# ---------------------------------------------------------------- machines

class Machine:
    """parts: name, positions, track (pairs of neighbouring positions) and, for a visible part,
    the switch it shows with the value at each position.
    allowed[a, b] is the set of position pairs at which parts a < b do not collide."""

    def __init__(self):
        self.parts, self.allowed = [], {}

    def add(self, name, positions, track, switch=None, shows=None):
        self.parts.append(dict(name=name, positions=list(positions), track=list(track),
                               switch=switch, shows=shows))
        return len(self.parts) - 1

    def contact(self, a, b, allowed):
        self.allowed[a, b] = set(allowed)


def tree_part(n, rule, i):
    """Positions, track and the set of settings of each position for switch i.
    Regions come first, then walls.  A wall position joins the two regions beside it."""
    reg, wal = regions(n, rule, i), walls(n, rule, i)
    place = {v: k for k, r in enumerate(reg) for v in r}
    track = []
    for h, w in enumerate(wal):
        v = min(w)
        track += [(len(reg) + h, place[v]), (len(reg) + h, place[v ^ 1 << i])]
    return reg, wal, track


def meet(rule, one, two):
    """Do two places have a common point in the complex?  A place is (switch, is it a wall, set)."""
    i, wi, s = one
    j, wj, t = two
    for v in s & t:
        if wi and wj:
            if v ^ 1 << i ^ 1 << j in rule:
                return True
        elif wi:
            if v ^ 1 << i in t:
                return True
        elif wj:
            if v ^ 1 << j in s:
                return True
        else:
            return True
    return False


def tree_machine(n, rule, short=False):
    """One two-position switch and one hidden part on a tree for every direction.
    With short=True (connected rules) a direction with at most one wall needs no hidden part."""
    rule = frozenset(rule)
    m, places, shown, hidden = Machine(), {}, {}, {}
    for i in range(n):
        reg, wal, track = tree_part(n, rule, i)
        if short and len(wal) <= 1:
            sides = [(i, False, r) for r in sorted(reg, key=lambda r: min(r) >> i & 1)]
            bits = [min(r) >> i & 1 for _, _, r in sides]
            k = m.add('switch %d' % i, range(len(sides)), [(0, 1)] if len(sides) == 2 else [],
                      i, bits)
            shown[i], places[k] = k, sides
            continue
        k = m.add('switch %d' % i, (0, 1), [(0, 1)], i, [0, 1])
        h = m.add('hidden %d' % i, range(len(reg) + len(wal)), track)
        shown[i], hidden[i] = k, h
        places[h] = [(i, False, r) for r in reg] + [(i, True, w) for w in wal]
        m.contact(k, h, {(a, p) for p, (_, wall, s) in enumerate(places[h]) for a in (0, 1)
                         if wall or min(s) >> i & 1 == a})
    for a, b in combinations(sorted(places), 2):
        m.contact(a, b, {(p, q) for p, x in enumerate(places[a]) for q, y in enumerate(places[b])
                         if meet(rule, x, y)})
    return m


def wall_bars(n, rule):
    """One two-position bar per wall of a connected rule, with the contacts between them.
    Returns the walls as (switch, far side) and the forbidden pairs."""
    rule = frozenset(rule)
    bars = []
    for i in range(n):
        for w in walls(n, rule, i):
            cut = {(v, v ^ 1 << i) for v in w}
            near = flood(min(rule), lambda v: (u for u in steps(n, rule)(v) if (v, u) not in cut))
            bars.append((i, rule - near))
    studs = []
    for a, b in combinations(range(len(bars)), 2):
        for x in (0, 1):
            for y in (0, 1):
                s = bars[a][1] if x else rule - bars[a][1]
                t = bars[b][1] if y else rule - bars[b][1]
                if not s & t:
                    studs.append((a, x, b, y))
    return bars, studs


# ---------------------------------------------------------------- the two examples

# a three by three board with a bridge from corner B to corner D, switches 0 to 4
BOARD = [[6, 22, 20], [14, 30, 28], [10, 26, 24]]
BRIDGE = [20, 21, 5, 1, 9, 11, 10]
GATE_X = [6, 22] + BRIDGE + [26, 24]          # A, top row, bridge, bottom row, C
GATE_Y = [6, 14] + BRIDGE[::-1] + [28, 24]    # A, left column, bridge backwards, right column, C


def seven():
    """38 settings on seven switches.  Switch 5 is gate x and switch 6 is gate y."""
    base = {v for row in BOARD for v in row} | set(BRIDGE)
    return base | {v | 32 for v in GATE_X} | {v | 64 for v in GATE_Y} | {6 | 96, 24 | 96}


# a hexagon in switches 2, 3, 4 with gates 0 and 1 that overlap at both ends
RING = [(0, 1, 4, 5), (4, 5, 12, 13), (12, 13, 14, 15), (12, 14, 28, 30), (28, 30, 24, 26),
        (24, 26, 16, 18), (16, 18, 0, 2)]


def five():
    """15 settings on five switches.  The gates cross at setting 12 and only touch at setting 0."""
    return {v for square in RING for v in square}


def ring_machine():
    """Five two-position switches and one hidden part with seven places on a circle."""
    m = Machine()
    for i in range(5):
        m.add('switch %d' % i, (0, 1), [(0, 1)], i, [0, 1])
    h = m.add('hidden ring', range(7), [(k, (k + 1) % 7) for k in range(7)])
    for i in range(5):
        m.contact(i, h, {(v >> i & 1, k) for k, sq in enumerate(RING) for v in sq})
    return m


# ---------------------------------------------------------------- two gates on a base

def reduce(w):
    out = []
    for x in w:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def inverse(w):
    return tuple(-x for x in reversed(w))


def loop_words(d, base):
    """A word in free letters for every step of a connected base, constant around every square.
    None if the squares cannot be used up one letter at a time."""
    base, start = set(base), min(base)
    word, seen, todo, letters = {}, {start}, [start], 0
    while todo:
        v = todo.pop(0)
        for w in steps(d, base)(v):
            if w not in seen:
                seen.add(w)
                todo.append(w)
                word[v, w] = word[w, v] = ()
    for v in sorted(base):
        for w in steps(d, base)(v):
            if (v, w) not in word:
                letters += 1
                word[v, w], word[w, v] = (letters,), (-letters,)
    squares = [(v, v | a, v | a | b, v | b) for v in base
               for a, b in combinations([1 << i for i in range(d)], 2)
               if not v & a and not v & b and {v | a, v | b, v | a | b} <= base]

    def around(q):
        return reduce(sum((word[q[k], q[(k + 1) % 4]] for k in range(4)), ()))
    while True:
        open_squares = [w for w in map(around, squares) if w]
        if not open_squares:
            return word
        for w in open_squares:
            once = [k for k, x in enumerate(w) if sum(abs(x) == abs(y) for y in w) == 1]
            if once:
                break
        else:
            return None
        k = once[0]
        value = inverse(w[k + 1:] + w[:k])
        if w[k] < 0:
            value = inverse(value)
        swap = {abs(w[k]): value, -abs(w[k]): inverse(value)}
        for e in word:
            word[e] = reduce(sum((swap.get(x, (x,)) for x in word[e]), ()))


def exponent(w):
    """The largest m such that the nontrivial reduced word w is an m-th power."""
    while w[0] == -w[-1]:
        w = w[1:-1]
    return max(m for m in range(1, len(w) + 1) if len(w) % m == 0 and w[:len(w) // m] * m == w)


def gate_places(d, base):
    """All connected sets on which a gate can be opened without making a Borromean corner."""
    base = frozenset(base)

    def close(s):
        s, todo = set(s), list(s)
        while todo:
            v = todo.pop()
            for a, b in combinations([1 << i for i in range(d) if v ^ 1 << i in s], 2):
                w = v ^ a ^ b
                if w in base and w not in s:
                    s.add(w)
                    todo += [w] + [w ^ 1 << i for i in range(d) if w ^ 1 << i in s]
        return frozenset(s)
    return flood_all([frozenset([v]) for v in base],
                     lambda s: (close(s | {w}) for v in s for w in steps(d, base)(v) if w not in s))


def flood_all(starts, neighbours):
    seen, todo = set(starts), list(starts)
    while todo:
        for w in neighbours(todo.pop()):
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen


def two_gates(d, base):
    """Search for a double crossing made by two gates that contain no loop.
    Returns (gate x, gate y, two places that are joined by a proper power of a loop) or None."""
    word = loop_words(d, base)
    if word is None:
        raise ValueError('the loops of this base are not free by inspection')
    if not any(word.values()):
        return None
    gates = []
    for s in sorted(gate_places(d, base), key=len, reverse=True):
        if any(s < t for t, _ in gates):
            continue
        phi, todo = {min(s): ()}, [min(s)]
        flat = True
        while todo and flat:
            v = todo.pop()
            for w in steps(d, s)(v):
                g = reduce(phi[v] + word[v, w])
                if w not in phi:
                    phi[w] = g
                    todo.append(w)
                flat = flat and phi[w] == g
        if flat:
            gates.append((s, phi))
    for (s, f), (t, g) in combinations(gates, 2):
        both = pieces(s & t, steps(d, s & t))
        shift = [reduce(f[min(c)] + inverse(g[min(c)])) for c in both]
        for a, b in combinations(range(len(both)), 2):
            w = reduce(shift[b] + inverse(shift[a]))
            if w and exponent(w) > 1:
                return s, t, both[a], both[b]
    return None


# ---------------------------------------------------------------- printing

def word(n, v):
    return ''.join(str(v >> i & 1) for i in range(n))


def describe(n, rule):
    rule = set(rule)
    c = corner(n, rule)
    if c:
        v, t = c
        print('Borromean corner: from', word(n, v), 'with switches', *t)
        print('Every machine with contacts between pairs hides a loop.')
        return
    if not median_pieces(n, rule):
        print('No Borromean corner, but the complex has a loop. The constructor does not apply.')
        return
    joined = len(pieces(rule, steps(n, rule))) == 1
    m = tree_machine(n, rule, short=joined)
    for p in m.parts:
        line = '%-9s %d positions' % (p['name'], len(p['positions']))
        if p['switch'] is None:
            line += ', neighbours ' + ' '.join('%d-%d' % e for e in p['track'])
        print(line)
    for (a, b), ok in sorted(m.allowed.items()):
        bad = [(x, y) for x in m.parts[a]['positions'] for y in m.parts[b]['positions']
               if (x, y) not in ok]
        if bad:
            print('%s and %s collide at' % (m.parts[a]['name'], m.parts[b]['name']),
                  *['%d,%d' % q for q in bad])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--allow', nargs='+', metavar='WORD')
    args = ap.parse_args()
    if args.allow:
        n = len(args.allow[0])
        describe(n, {sum(int(c) << i for i, c in enumerate(w)) for w in args.allow})
        return
    rule = seven()
    print('The rule on seven switches: %d settings, corner: %s' % (len(rule), corner(7, rule)))
    print('Board, switches 0 to 4')
    for row in BOARD:
        print('  ', ' '.join(word(5, v) for v in row))
    print('Bridge  ', ' '.join(word(5, v) for v in BRIDGE))
    print('Gate x open along', ' '.join(word(5, v) for v in GATE_X))
    print('Gate y open along', ' '.join(word(5, v) for v in GATE_Y))
    print('Both open only at', word(5, 6), word(5, 24))


if __name__ == '__main__':
    main()
