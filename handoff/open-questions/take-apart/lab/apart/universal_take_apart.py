"""Check the two stages of research/apart/universal_take_apart.md on small cases.

Stage 1: random puzzles with removals that obey the law of removal are written as rules
"at least one of these things is true". The program lists all settings of the main parts and
compares them with the puzzle: every position is shown, settings with the same reading are joined
without a change of the reading, and the single steps and group steps that change the reading are
exactly the moves.
Stage 2: one rule as a selector and two chains of bars. For every truth table of the choices the
settings of the bars are joined, and they exist exactly when a choice is true.
Last, all two-part puzzles with one place per part and 'out' are counted, closed and open.

Run: python -B lab/apart/universal_take_apart.py [number of random puzzles]
"""
import itertools
import random
import sys


class Puzzle:
    """Positions are numbers. there[x] is a frozenset, away[v][x] a position, moves a set of pairs."""

    def __init__(self, n, there, away, moves):
        self.n, self.there, self.away, self.moves = n, there, away, moves

    def rest(self, x, keep):
        for v in range(self.n):
            if v not in keep:
                x = self.away[v][x]
        return x

    def lawful(self):
        for x, y in self.moves:
            if (y, x) not in self.moves:
                return False
            for v in range(self.n):
                p, q = self.away[v][x], self.away[v][y]
                if p != q and (p, q) not in self.moves:
                    return False
        return True


def random_puzzle(rng):
    """Two parts. Sets of positions for {}, {0}, {1}, {0,1} with maps that fit together."""
    none = ["n%d" % i for i in range(rng.randint(1, 2))]
    one = [[("s%d%d" % (v, i), rng.choice(none)) for i in range(rng.randint(1, 3))] for v in (0, 1)]
    pairs = [(a, b) for a in one[0] for b in one[1] if a[1] == b[1]]
    both = [("b%d" % i, rng.choice(pairs)) for i in range(rng.randint(1, 4))] if pairs else []
    names = none + [a[0] for a in one[0]] + [b[0] for b in one[1]] + [c[0] for c in both]
    num = {name: i for i, name in enumerate(names)}
    there = [None] * len(names)
    away = [list(range(len(names))) for _ in (0, 1)]
    for z in none:
        there[num[z]] = frozenset()
    for v in (0, 1):
        for name, down in one[v]:
            there[num[name]] = frozenset([v])
            away[v][num[name]] = num[down]
    for name, (a, b) in both:
        there[num[name]] = frozenset([0, 1])
        away[1][num[name]] = num[a[0]]
        away[0][num[name]] = num[b[0]]
    puzzle = Puzzle(2, there, away, set())
    options = [(x, y) for x in range(len(names)) for y in range(x) if there[x] == there[y]]
    options += [(x, away[v][x]) for x in range(len(names)) for v in there[x]]
    todo = [o for o in options if rng.random() < 0.3]
    while todo:
        x, y = todo.pop()
        if x == y or (x, y) in puzzle.moves:
            continue
        puzzle.moves |= {(x, y), (y, x)}
        todo += [(away[v][x], away[v][y]) for v in (0, 1)]
    assert puzzle.lawful()
    return puzzle


HOME, DOOR, GONE = 0, 1, 2


def rules(p):
    """Each rule is a dictionary: main part -> set of places at which this choice is true."""
    xs, vs = range(len(p.there)), range(p.n)
    sets = [frozenset(c) for k in range(p.n + 1) for c in itertools.combinations(vs, k)]
    near = lambda x, y: x == y or (x, y) in p.moves
    out = [dict([("g", {2})] + [(("a", x), {1}) for x in xs]),
           dict([("g", {0})] + [(("b", x), {1}) for x in xs])]
    for c in "ab":
        out += [{(c, x): {0}, (c, y): {0}} for x in xs for y in range(x)]
        out += [{(c, x): {0}, ("v", v): {GONE}} for x in xs for v in vs if v not in p.there[x]]
    for x in xs:
        for y in xs:
            for u in sets:
                if not near(p.rest(x, u), p.rest(y, u)):
                    out.append(dict([("g", {0, 2}), (("a", x), {0}), (("b", y), {0})] +
                                    [(("v", v), {GONE}) for v in u]))
    for v in vs:
        out.append({("v", v): {HOME, GONE}, "g": {0}})
        out += [{("v", v): {HOME, GONE}, ("v", w): {HOME, GONE}} for w in range(v)]
        for y in xs:
            for u in sets:
                if v not in u and (p.rest(y, u | {v}), p.rest(y, u)) not in p.moves:
                    out.append(dict([(("v", v), {HOME, GONE}), (("a", y), {0})] +
                                    [(("v", w), {GONE}) for w in u]))
    return out


def check_stage_one(p):
    xs = range(len(p.there))
    parts = ["g"] + [("v", v) for v in range(p.n)] + [(c, x) for c in "ab" for x in xs]
    spot = {part: i for i, part in enumerate(parts)}
    listed = [[(spot[q], ok) for q, ok in rule.items()] for rule in rules(p)]
    # the switches of one notebook are at most one on, which rule 2 says anyway
    book = [tuple(int(i == j) for i in xs) for j in [-1, *xs]]
    legal = [(g, *w, *a, *b) for g in range(3) for w in itertools.product(range(3), repeat=p.n)
             for a in book for b in book
             if all(any((g, *w, *a, *b)[i] in ok for i, ok in rule) for rule in listed)]
    known = set(legal)

    def read(m):
        note = m[1 + p.n:1 + p.n + len(xs)] if m[0] <= 1 else m[1 + p.n + len(xs):]
        return p.rest(note.index(1), {v for v in range(p.n) if m[1 + v] != GONE})

    boss = {m: m for m in legal}

    def find(m):
        while boss[m] != m:
            boss[m] = boss[boss[m]]
            m = boss[m]
        return m

    seen = set()
    for m in legal:
        for i in range(len(m)):
            for d in (-1, 1):
                k = m[:i] + (m[i] + d,) + m[i + 1:]
                if k in known:
                    if read(k) == read(m):
                        boss[find(k)] = find(m)
                    else:
                        seen.add((read(m), read(k)))
    assert {read(m) for m in legal} == set(xs)
    assert len({find(m) for m in legal}) == len(xs)
    assert seen == p.moves
    # group steps: every rule keeps one true choice
    groups = 0
    if len(legal) < 400:
        for m in legal:
            for k in legal:
                if m != k and all(abs(a - b) <= 1 for a, b in zip(m, k)) and \
                        all(any(m[i] in ok and k[i] in ok for i, ok in rule) for rule in listed):
                    groups += 1
                    assert read(m) == read(k) or (read(m), read(k)) in p.moves
    return len(legal), len(listed), groups


def check_chain(k):
    """All settings of one selector and two chains of length k, for every truth table."""
    def chain_ok(need, t, u, true):
        return not (need and t[0] == 0) and all(
            (t[j] != -1 or true[j]) and (t[j] != 1 or (j + 1 < k and u[j] == 1)) and
            (j + 1 >= k or u[j] == 0 or t[j + 1] != 0) for j in range(k))

    for true in itertools.product((False, True), repeat=k):
        fine = {need: [(t, u) for t in itertools.product((-1, 0, 1), repeat=k)
                       for u in itertools.product((0, 1), repeat=k - 1) if chain_ok(need, t, u, true)]
                for need in (False, True)}
        legal = {(s, a, b) for s in (0, 1) for a in fine[s == 0] for b in fine[s == 1]}
        assert bool(legal) == any(true)
        if not legal:
            continue
        flat = lambda m: (m[0], *m[1][0], *m[1][1], *m[2][0], *m[2][1])
        states = {flat(m) for m in legal}
        start = next(iter(states))
        todo, done = [start], {start}
        while todo:
            m = todo.pop()
            for i in range(len(m)):
                for d in (-1, 1):
                    n = m[:i] + (m[i] + d,) + m[i + 1:]
                    if n in states and n not in done:
                        done.add(n)
                        todo.append(n)
        assert done == states
    return True


def count_small():
    """Two parts, each in or out. A puzzle is a nonempty set of settings with a set of single steps."""
    settings = list(itertools.product((0, 1), repeat=2))
    steps = [(a, b) for a in settings for b in settings
             if a < b and sum(i != j for i, j in zip(a, b)) == 1]
    closed = opened = 0
    reach = set()
    for k in range(1, 5):
        for r in itertools.combinations(settings, k):
            inside = [e for e in steps if e[0] in r and e[1] in r]
            for j in range(len(inside) + 1):
                for t in itertools.combinations(inside, j):
                    closed += 1
                    drop = lambda s, v: tuple(1 if i == v else c for i, c in enumerate(s))
                    good = all(drop(s, v) in r for s in r for v in (0, 1)) and all(
                        drop(a, v) == drop(b, v) or (drop(a, v), drop(b, v)) in t
                        for a, b in t for v in (0, 1))
                    opened += good
                    got, todo = {(0, 0)}, [(0, 0)]
                    while todo:
                        s = todo.pop()
                        for a, b in t:
                            for c, d in ((a, b), (b, a)):
                                if c == s and d not in got:
                                    got.add(d)
                                    todo.append(d)
                    if (0, 0) in r:
                        reach.add((frozenset(got), frozenset(e for e in t if e[0] in got), good))
    shapes = {s[:2] for s in reach}
    fine = {s[:2] for s in reach if s[2]}
    return closed, opened, len(shapes), len(fine), shapes - fine


if __name__ == "__main__":
    number = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(7)
    most = total = 0
    for _ in range(number):
        size, count, groups = check_stage_one(random_puzzle(rng))
        most, total = max(most, size), total + groups
    print(number, "random puzzles agree with their rules, up to", most, "settings,", total, "group steps")
    for k in range(1, 5):
        check_chain(k)
    print("chains for rules with 1 to 4 choices are joined")
    closed, opened, shapes, fine, rest = count_small()
    print("two parts, in or out:", closed, "closed puzzles,", opened, "of them obey the law")
    print("seen from home:", shapes, "puzzles,", fine, "of them obey the law")
    for s in sorted(rest, key=lambda s: (len(s[0]), len(s[1]))):
        print("  not open:", sorted(s[0]), sorted(s[1]))
