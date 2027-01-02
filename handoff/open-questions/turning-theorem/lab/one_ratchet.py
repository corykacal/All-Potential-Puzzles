"""One ratcheted shaft plays every finite puzzle, one-way moves included. A small exact check.

The machine has two-position pieces and ONE one-way element. The element is a list of stops, a set of
allowed steps between stops, and a zone for every stop:

  'a'  before the point of no return     the machine shows X
  'w'  under way (only for loose play)   the machine shows nothing
  'b'  past the point of no return       the machine shows Y
  'c'  on the way back to 'a'            the machine shows X

Pieces: two copies of the n bits X, two copies of the n bits Y, two gate pieces for every NAND gate of a
circuit that tells which pairs (X, Y) are moves, and two pieces q and r. `rules` lists the rules. Each
rule asks that one of at most three choices is met, and a choice is one piece in one position or the
element in one set of zones.

The pieces and the element can also be shafts that turn. `turning` checks small boxes of crossed shafts
with a pawl on a grid of angles, with all shafts turning at once, against the same rules on paper.

`check` explores all legal states and tests three things that together say "plays with exactly k changes
of the reading match solutions with exactly k moves":
  1. a step that changes the last reading is a move of the puzzle,
  2. two states that show the same position are joined in both directions without a change,
  3. every move of the puzzle can be made.
Standard library only. Run `python3 -B one_ratchet.py` for a short report.
"""
from heapq import heappop, heappush
from itertools import product


def wheel(stops, back=()):
    """A ring of `stops` stops. Forward is always free. `back` lists the gaps i (between stop i and
    stop i+1) that may also be crossed backward. Returns (states, steps, zone of a state)."""
    steps = {i: [(i + 1) % stops] for i in range(stops)}
    for i in back:
        steps[(i + 1) % stops].append(i)
    return steps


def loose_wheel(stops, slack):
    """A one-way clutch that can back up by `slack` stops from the furthest point that it has reached,
    wherever this point is. A state is (stop, room left behind us that was already used)."""
    steps = {}
    for t in range(stops):
        for s in range(slack + 1):
            out = [((t + 1) % stops, max(s - 1, 0))]
            if s < slack:
                out.append(((t - 1) % stops, s + 1))
            steps[t, s] = out
    return steps


def rules(n, gates, out):
    """The rules. Pieces are named by tuples. A choice is ('z', set of zones) or (piece, bool)."""
    def claim(w, val):
        kind, i = w
        if kind == 'x':
            return (('x', i, 0), val)
        if kind == 'y':
            return (('y', i, 0), val)
        return (('g', i, val), True)
    F = []
    for i in range(n):
        x, x2, y, y2 = ('x', i, 0), ('x', i, 1), ('y', i, 0), ('y', i, 1)
        F += [[('z', 'b'), (x, False), (x2, True)], [('z', 'b'), (x, True), (x2, False)]]
        F += [[('q', False), (y, False), (y2, True)], [('q', False), (y, True), (y2, False)]]
        F += [[('r', False), (x, False), (y, True)], [('r', False), (x, True), (y, False)]]
    F += [[('z', 'ac'), ('q', True)], [('z', 'bc'), ('q', False), claim(out, True)],
          [('z', 'awb'), ('q', False), ('r', True)]]
    for k, (l, r) in enumerate(gates):
        F += [[(('g', k, True), False), claim(l, False), claim(r, False)],
              [(('g', k, False), False), claim(l, True)], [(('g', k, False), False), claim(r, True)]]
    return F


def value(gates, out, x, y):
    v = []
    def get(w):
        return {'x': x, 'y': y, 'g': v}[w[0]][w[1]]
    for l, r in gates:
        v.append(not (get(l) and get(r)))
    return bool(get(out))


def check(n, gates, out, steps, zone, free_back=False):
    """True if the machine is the puzzle x -> y for x != y whenever the circuit accepts (x, y). The
    circuit has to accept (x, x). Returns a text that names the first failure, or 'ok'."""
    F = rules(n, gates, out)
    pieces = [('x', i, c) for i in range(n) for c in (0, 1)] + [('y', i, c) for i in range(n) for c in (0, 1)]
    pieces += [('g', k, v) for k in range(len(gates)) for v in (False, True)] + ['q', 'r']
    at = {p: j for j, p in enumerate(pieces)}
    zones = sorted(set(zone.values()))
    legal = {z: set() for z in zones}
    for z in zones:
        G = [[(at[p], v) for p, v in f if p != 'z'] for f in F if not any(p == 'z' and z in v for p, v in f)]
        for s in product((False, True), repeat=len(pieces)):
            if all(any(s[j] == v for j, v in f) for f in G):
                legal[z].add(s)
    X, Y = [at['x', i, 0] for i in range(n)], [at['y', i, 0] for i in range(n)]

    def sees(z, s):
        return None if z == 'w' else tuple(s[j] for j in (Y if z == 'b' else X))
    move = {(x, y) for x in product((False, True), repeat=n) for y in product((False, True), repeat=n)
            if x != y and value(gates, out, x, y)}
    for x in product((False, True), repeat=n):
        assert value(gates, out, x, x)
    want = move | {(y, x) for x, y in move} if free_back else move

    def nexts(st):
        e, s, last = st
        for j in range(len(s)):
            t = s[:j] + (not s[j],) + s[j + 1:]
            if t in legal[zone[e]]:
                yield (e, t, sees(zone[e], t) or last)
        for f in steps[e]:
            if s in legal[zone[f]]:
                yield (f, s, sees(zone[f], s) or last)
    settled = [(e, s, sees(zone[e], s)) for e in steps if zone[e] != 'w' for s in legal[zone[e]]]
    done = set()
    made = set()
    for x in product((False, True), repeat=n):
        mine = [st for st in settled if st[2] == x]
        seen, todo = {mine[0]}, [mine[0]]
        while todo:
            for t in nexts(todo.pop()):
                if t[2] != x:
                    made.add((x, t[2]))
                elif t not in seen:
                    seen.add(t)
                    todo.append(t)
        if not all(st in seen for st in mine):
            return 'some state with the same reading is out of reach'
        # Backward: every state of this reading reaches the first one.
        back = {}
        for st in seen:
            for t in nexts(st):
                back.setdefault(t, []).append(st)
        home, todo = {mine[0]}, [mine[0]]
        while todo:
            for t in back.get(todo.pop(), []):
                if t not in home:
                    home.add(t)
                    todo.append(t)
        if not all(st in home for st in mine):
            return 'some state is a trap'
        done |= seen
    if made - want:
        return 'a play makes a step that is no move'
    if want - made:
        return 'a move can not be played'
    return 'ok'


# Small circuits on one bit: gates are pairs of wires, a wire is ('x', i), ('y', i) or ('g', k).
X0, Y0 = ('x', 0), ('y', 0)
ONE_WAY = ([(Y0, Y0), (X0, ('g', 0))], ('g', 1))  # not (x and not y), so the only move is 0 -> 1
ALL = ([(X0, X0), (X0, ('g', 0))], ('g', 1))  # both flips are moves


# Turning shafts. Angles are counted in twelfths of a turn.
TWELVE = 12


def apart(a, b):
    """The angle between two directions, in twelfths of a turn."""
    d = (a - b) % TWELVE
    return min(d, TWELVE - d)


def turning(places, rule_list, pawl):
    """Compare turning with the rules. `places` gives the number of places (2 or 3) of every switch
    shaft, and shaft 0 carries the ratchet when `pawl` is true: its angle can't go back from 2 twelfths
    (60 degrees) to 1 twelfth. A rule is a list of up to three choices (shaft, set of places).

    A switch fan stands in the way while its shaft is at most 75 degrees (three places) or 100 degrees
    (two places) away from a place that the choice does not allow. A rule fan stands in the way while
    the rule shaft is at most 75 degrees away from its choice. Two fans in the way of each other
    collide. The record of a shaft is the nearest place, and on a border the place above it, so the
    ratcheted shaft has the record 1 exactly when the pawl has dropped behind the tooth.

    Returns (least changes by turning, least changes by the rules), two dictionaries that say for
    every pair of legal settings how many changes of the record are needed."""
    n, m = len(places), len(rule_list)
    wide = {2: 3, 3: 2}  # blocked up to so many twelfths: 100 degrees holds 3, 75 degrees holds 2
    step = [TWELVE // q for q in places]

    def record(pose):
        return tuple(((pose[i] + step[i] // 2) % TWELVE) // step[i] for i in range(n))

    def fits(pose):
        for r, c in enumerate(rule_list):
            for k in range(3):
                i, good = c[k % len(c)]
                if apart(pose[n + r], 4 * k) <= 2 and any(
                        v not in good and apart(pose[i], step[i] * v) <= wide[places[i]]
                        for v in range(places[i])):
                    return False
        return True

    poses = {p for p in product(range(TWELVE), repeat=n + m) if fits(p)}
    shifts = [d for d in product((-1, 0, 1), repeat=n + m) if any(d)]

    def legal(x):
        return all(any(x[i] in good for i, good in c) for c in rule_list)

    def least(start, nexts, label):
        best, heap, out = {start: 0}, [(0, start)], {}
        while heap:
            k, u = heappop(heap)
            if k > best[u]:
                continue
            out.setdefault(label(u), k)
            for v, cost in nexts(u):
                if k + cost < best.get(v, k + cost + 1):
                    best[v] = k + cost
                    heappush(heap, (k + cost, v))
        return out

    def turn(p):
        for d in shifts:
            if pawl and p[0] == 2 and d[0] == -1:
                continue
            q = tuple((a + b) % TWELVE for a, b in zip(p, d))
            if q in poses:
                yield q, sum(a != b for a, b in zip(record(p), record(q)))

    def move(x):
        for i in range(n):
            for v in {(x[i] + 1) % places[i], (x[i] - 1) % places[i]}:
                if pawl and i == 0 and (x[0], v) == (1, 0):
                    continue
                y = x[:i] + (v,) + x[i + 1:]
                if legal(y):
                    yield y, 1

    a, b = {}, {}
    for x in product(*(range(q) for q in places)):
        if legal(x):
            rest = [p for p in poses if all(p[i] == step[i] * x[i] for i in range(n)) and record(p) == x]
            for start in rest[:2]:
                for y, k in least(start, turn, record).items():
                    assert a.setdefault((x, y), k) == k
            for y, k in least(x, move, lambda s: s).items():
                b[x, y] = k
    return a, b


def zones(stops, slack=0):
    """One stop 'a', `slack` stops 'w', one stop 'b', and the rest 'c'."""
    return ['a'] + ['w'] * slack + ['b'] + ['c'] * (stops - slack - 2)


def report():
    rows = []
    for name, (gates, out) in (('one-way', ONE_WAY), ('both ways', ALL)):
        for stops in (2, 3, 4, 5):
            z = dict(enumerate(zones(stops)))
            rows.append((name, f'{stops} stops, every gap one-way', check(1, gates, out, wheel(stops), z)))
            rows.append((name, f'{stops} stops, one gap one-way',
                         check(1, gates, out, wheel(stops, range(1, stops)), z)))
            rows.append((name, f'{stops} stops, no gap one-way, against the puzzle',
                         check(1, gates, out, wheel(stops, range(stops)), z)))
            rows.append((name, f'{stops} stops, no gap one-way, against the puzzle with all moves reversible',
                         check(1, gates, out, wheel(stops, range(stops)), z, True)))
        for slack in (1, 2):
            for stops in range(slack + 2, slack + 5):
                for w in range(slack + 1):
                    if stops < w + 2:
                        continue
                    z = {(t, s): zones(stops, w)[t] for t in range(stops) for s in range(slack + 1)}
                    rows.append((name, f'{stops} stops, backs up by {slack}, {w} stops under way',
                                 check(1, gates, out, loose_wheel(stops, slack), z)))
    return rows


if __name__ == '__main__':
    for row in report():
        print(*row, sep=' | ')
