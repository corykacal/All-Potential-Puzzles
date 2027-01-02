"""One loose key and pushes of one cell: a machine for every rule on up to four plates.

The model is the one of proofs/OneKey.lean. A plate is pulled out (0) or pushed in (1), and
the two places are one cell apart along its axis. One loose key slides in steps of one cell.
A rule is the set of legal settings of the plates. A table gives, for each place of the key,
one letter for each plate:

  O  the plate fits only when it is pulled out
  I  the plate fits only when it is pushed in
  F  the plate fits both ways, so it can be pushed here

The key can be only at the places in the table. Pushing plate i moves its solid by one cell.
So if g is one push of plate i away from h, then plate i fits pulled out at h exactly when
it fits pushed in at g. Every table with this property comes from solids (`shaped`).

Run with `py -3 -B lab/one_key_small.py` and one of
  (nothing)               print and check the saved small machines
  map 0110...             the flat machine for a rule on four plates, 16 digits, one for each
                          setting 0000, 0001, ..., 1111 in this order
  search N RULE           look for a machine in a small cube. RULE is `one_or_two`,
                          `at_least_one` or 2^N digits. Needs the package python-sat.
"""
import itertools
import sys

UNITS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def settings(n):
    return list(itertools.product((0, 1), repeat=n))


def flip(x, i):
    return x[:i] + (1 - x[i],) + x[i + 1:]


def one_or_two(n):
    return {x for x in settings(n) if 1 <= sum(x) <= 2}


def at_least_one(n):
    return {x for x in settings(n) if sum(x) >= 1}


def from_digits(text):
    n = {2: 1, 4: 2, 8: 3, 16: 4, 32: 5, 64: 6}[len(text)]
    return {x for x, c in zip(settings(n), text) if c == "1"}


def push(axes, strokes, i):
    return tuple(strokes[i] if a == axes[i] else 0 for a in range(3))


def plus(h, d, t=1):
    return (h[0] + t * d[0], h[1] + t * d[1], h[2] + t * d[2])


# Saved machines: number of plates, axes (0, 1, 2), direction of each push, table.
# Each has the fewest places of the key that are possible for its rule. Two plates are never
# free at one place, so every pair of neighbouring settings needs a place of its own.
SMALL = {
    "one or two of three": (one_or_two, (0, 1, 2), (1, 1, 1), {
        (0, 0, 1): "FOI", (0, 1, 0): "OIF", (0, 1, 1): "OFI",
        (1, 0, 0): "IFO", (1, 0, 1): "IOF", (1, 1, 0): "FIO"}),
    "one or two of four": (one_or_two, (0, 0, 1, 2), (1, -1, 1, 1), {
        (0, 0, 0): "FIOO", (0, 0, 1): "OIOF", (0, 0, 2): "OFOI", (0, 1, 1): "OIFO",
        (0, 2, 1): "OFIO", (1, 0, 0): "IFOO", (1, 0, 1): "IOOF", (1, 0, 2): "FOOI",
        (1, 1, 1): "IOFO", (1, 1, 2): "OOFI", (1, 2, 1): "FOIO", (1, 2, 2): "OOIF"}),
}

# One flat map for every rule on four plates a, b, c, d in which "all pulled out" is not
# legal. All plates are pushed along the third axis and the key moves in the flat map.
# `ab` is the setting in which a and b are pushed in, `a-ab` the cell where b is pushed.
MAP = """
a     a      a      a    a      a      a      a-ab
a     ac-abc abc    abc  abc    abc    abc    ab-abc
a     ac     c-ac   c    c-bc   bc     bc-abc ab
a-ac  ac-acd .      c-cd .      bc-bcd b-bc   ab
a     acd    cd-acd cd   cd-bcd bcd    b-ab   ab
a-ad  ad-acd .      d-cd .      bd-bcd b-bd   ab
.     ad     d-ad   d    d-bd   bd     bd-abd ab
abcd  ad-abd abd    abd  abd    abd    abd    ab-abd
"""


def read_map():
    rows = [r.split() for r in MAP.strip().splitlines()]
    name = lambda s: tuple(int(c in s) for c in "abcd")
    return {(x, 7 - k): tuple(name(s) for s in t.split("-"))
            for k, r in enumerate(rows) for x, t in enumerate(r) if t != "."}


def needs(cell):
    """For one cell of the map: each setting that may be legal there, with the settings that
    must belong to the rule and the settings that must not."""
    full = (1, 1, 1, 1)
    threes = [flip(full, i) for i in range(4)]
    low, high = cell[0], cell[-1]
    if low == full:
        return {full: ({full}, set(threes))}
    out = {low: ({low}, set()), high: ({high}, set())}
    if sum(low) == 2:
        v, w = [flip(low, i) for i in range(4) if not low[i]]
        out[full] = ({full, v, w}, set())
        for s in (v, w):
            out.setdefault(s, ({low, v, w, full}, set()))
    if sum(low) == 3:
        out[full] = ({full, low}, set())
    return out


def flat(rule):
    """A table for any rule on four plates: axes, directions, table."""
    axes, strokes = (2, 2, 2, 2), (1, 1, 1, 1)
    missing = [x for x in settings(4) if x not in rule]
    if not missing:
        return axes, strokes, {(0, 0, 0): "FFFF"}
    turn = lambda x: tuple(a ^ b for a, b in zip(x, missing[0]))
    turned = {turn(x) for x in rule}
    table = {}
    for (x, y), cell in read_map().items():
        here = [turn(s) for s, (yes, no) in needs(cell).items()
                if yes <= turned and not no & turned]
        if here:
            table[x, y, 0] = "".join("F" if len({s[i] for s in here}) == 2 else "OI"[here[0][i]]
                                     for i in range(4))
    return axes, strokes, table


def fits(letter, pushed):
    return letter == "F" or letter == "OI"[pushed]


def shaped(axes, strokes, table):
    """Does the table come from solids that move by one cell?"""
    for i in range(len(axes)):
        d = push(axes, strokes, i)
        for h, word in table.items():
            g = plus(h, d)
            if g in table and fits(word[i], 0) != fits(table[g][i], 1):
                return False
    return True


def faults(rule, axes, strokes, table):
    """Reasons why the table is not the puzzle of the rule. An empty list means that it is,
    when parts move one at a time and also when several parts are pushed together."""
    n, bad = len(axes), []
    if not shaped(axes, strokes, table):
        bad.append("no solids")
    place = {x: {h for h, w in table.items() if all(map(fits, w, x))} for x in settings(n)}
    for x in settings(n):
        if (x in rule) != bool(place[x]):
            bad.append("setting %s" % (x,))
        todo = list(place[x])[:1]
        seen = set(todo)
        while todo:
            h = todo.pop()
            for u in UNITS:
                g = plus(h, u)
                if g in place[x] and g not in seen:
                    seen.add(g)
                    todo.append(g)
        if seen != place[x]:
            bad.append("the key cannot reach all places in %s" % (x,))
    for x in rule:
        for i in range(n):
            if flip(x, i) in rule and not place[x] & place[flip(x, i)]:
                bad.append("plate %d cannot move in %s" % (i, x))
        for y in rule:
            moved = [i for i in range(n) if x[i] != y[i]]
            ways = {plus((0, 0, 0), push(axes, strokes, i), y[i] - x[i]) for i in moved}
            if len(moved) < 2 or len(ways) > 1:
                continue
            front = {x}
            for _ in moved:
                front = {flip(z, i) for z in front for i in moved if z[i] == x[i]} & set(rule)
            d = ways.pop()
            if y not in front and any(h in place[y] or plus(h, d) in place[y] for h in place[x]):
                bad.append("a joint push skips from %s to %s" % (x, y))
    return bad


def search(rule, axes, strokes, box, joint=True, most=None, rounds=None):
    """Look for a table in a box of key places with a SAT solver. `joint` also forbids that
    plates pushed together skip a setting. `most` bounds the number of places."""
    from pysat.card import CardEnc
    from pysat.solvers import Solver
    n = len(axes)
    cells = list(itertools.product(*[range(b) for b in box]))
    inside, top, clauses = set(cells), [0], []
    rounds = sum(box) + 2 if rounds is None else rounds

    def new():
        top[0] += 1
        return top[0]
    d = [push(axes, strokes, i) for i in range(n)]
    free = {h: new() for h in cells}
    shape = {}

    def need(x, h):
        keys = [(i, plus(h, d[i], -x[i])) for i in range(n)]
        for k in keys:
            if k not in shape:
                shape[k] = new()
        return [free[h]] + [shape[k] for k in keys]
    legal = {}
    for x in settings(n):
        for h in cells:
            q = need(x, h)
            if x not in rule:
                clauses.append([-v for v in q])
                continue
            v = legal[x, h] = new()
            clauses += [[-v, w] for w in q] + [[v] + [-w for w in q]]
    for x in rule:
        root = {h: new() for h in cells}
        clauses.append(list(root.values()))
        last = None
        for h in cells:
            s = new()
            clauses += [[-root[h], s], [-root[h], legal[x, h]]]
            if last:
                clauses += [[-last, s], [-last, -root[h]]]
            last = s
        reach = root
        for _ in range(rounds):
            more = {h: new() for h in cells}
            for h in cells:
                near = [reach[plus(h, u)] for u in UNITS if plus(h, u) in inside]
                clauses += [[-more[h], legal[x, h]], [-more[h], reach[h]] + near]
            reach = more
        clauses += [[-legal[x, h], reach[h]] for h in cells]
        for i in range(n):
            y = flip(x, i)
            if not x[i] and y in rule:
                both = []
                for h in cells:
                    e = new()
                    both.append(e)
                    clauses += [[-e, legal[x, h]], [-e, legal[y, h]]]
                clauses.append(both)
        for y in rule if joint else ():
            moved = [i for i in range(n) if x[i] != y[i]]
            ways = {plus((0, 0, 0), d[i], y[i] - x[i]) for i in moved}
            front = {x}
            for _ in moved:
                front = {flip(z, i) for z in front for i in moved if z[i] == x[i]} & set(rule)
            if len(moved) > 1 and len(ways) == 1 and y not in front:
                step = ways.pop()
                for h in cells:
                    clauses.append([-legal[x, h], -legal[y, h]])
                    if plus(h, step) in inside:
                        clauses.append([-legal[x, h], -legal[y, plus(h, step)]])
    if most is not None:
        used = CardEnc.atmost(list(free.values()), most, top_id=top[0])
        clauses += used.clauses
    with Solver(name="cadical153", bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        true = {v for v in solver.get_model() if v > 0}
    table = {}
    for h in cells:
        here = [x for x in rule if legal[x, h] in true]
        if here:
            table[h] = "".join("F" if len({x[i] for x in here}) == 2 else "OI"[here[0][i]]
                               for i in range(n))
    return table


def layouts(n):
    """Axes and directions of n plates up to symmetry. Turning an axis around changes all
    directions on it."""
    seen = []
    for count in itertools.product(range(n + 1), repeat=6):
        if sum(count) != n:
            continue
        pairs = [tuple(sorted(count[2 * a:2 * a + 2], reverse=True)) for a in range(3)]
        key = tuple(sorted(pairs, key=lambda p: (-sum(p), p)))
        if key not in seen:
            seen.append(key)
            yield (tuple(a for a in range(3) for _ in range(sum(key[a]))),
                   tuple(s for a in range(3) for s in [1] * key[a][0] + [-1] * key[a][1]))


def show(table):
    return ", ".join("%d%d%d %s" % (*h, w) for h, w in sorted(table.items()))


def main(args):
    if not args:
        for name, (rule, axes, strokes, table) in SMALL.items():
            bad = faults(rule(len(axes)), axes, strokes, table)
            print("%s: axes %s, pushes %s, %d places, %s" % (
                name, axes, strokes, len(table), "; ".join(bad) or "correct"))
            print("  " + show(table))
    elif args[0] == "map":
        rule = from_digits(args[1])
        axes, strokes, table = flat(rule)
        for y in range(7, -1, -1):
            print(" ".join(table.get((x, y, 0), "....") for x in range(8)))
        print("; ".join(faults(rule, axes, strokes, table)) or "correct")
    elif args[0] == "search":
        n = int(args[1])
        rule = {"one_or_two": one_or_two, "at_least_one": at_least_one}.get(
            args[2], lambda n: from_digits(args[2]))(n)
        for axes, strokes in layouts(n):
            table = search(rule, axes, strokes, (3, 3, 3))
            print(axes, strokes, show(table) if table else "none in 3 x 3 x 3", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
