"""Types of puzzles under fair and stretched transformations.

A puzzle is a list `moves` (moves[p] is a bit mask of positions), a bit mask `goals`, and a start.
Three ways to compare are implemented by splitting classes until nothing changes:

fair    every move is answered by one move
tight   a move is answered by a walk that stays in the old class and then steps into the new one
loose   a move is answered by any walk, and only its end is compared

`kind` gives the number that decides loose sameness when solved puzzles stay solved:
0 for a solved position, and 1 + (smallest number that no reachable position has) for the others.

Run `python -B lab/fair_forms.py` for the tables of research/universal/fair_transformations.md.
Run it with `--full` to count the fair types with four positions as well.
"""
import itertools
import math
import sys


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def closure(moves):
    """Positions reachable from each position, itself included."""
    reach = [m | 1 << p for p, m in enumerate(moves)]
    for k in range(len(moves)):
        for p in range(len(moves)):
            if reach[p] >> k & 1:
                reach[p] |= reach[k]
    return reach


def split(n, goals, view):
    """Coarsest partition that `view(p, color)` cannot split. Returns the class of each position."""
    color = [goals >> p & 1 for p in range(n)]
    count = len(set(color))
    while True:
        names = {}
        color = [names.setdefault((color[p], view(p, color)), len(names)) for p in range(n)]
        if len(names) == count:
            return color
        count = len(names)


def fair(moves, goals):
    return split(len(moves), goals, lambda p, c: frozenset(c[q] for q in bits(moves[p])))


def loose(moves, goals):
    reach = closure(moves)
    return split(len(moves), goals, lambda p, c: frozenset(c[q] for q in bits(reach[p])))


def tight(moves, goals):
    def view(p, c):
        seen, todo, out = {p}, [p], set()
        while todo:
            for q in bits(moves[todo.pop()]):
                if c[q] != c[p]:
                    out.add(c[q])
                elif q not in seen:
                    seen.add(q)
                    todo.append(q)
        return frozenset(out)
    return split(len(moves), goals, view)


def mex(mask):
    return (~mask & mask + 1).bit_length() - 1


def kinds(moves, goals):
    """The kind of every position. Goals must not be left once reached."""
    n, reach = len(moves), closure(moves)
    assert all(moves[g] & ~goals == 0 for g in bits(goals))
    kind = [0 if goals >> p & 1 else None for p in range(n)]
    for p in sorted(range(n), key=lambda p: bin(reach[p]).count("1")):
        if kind[p] is None:
            seen = 0
            for q in bits(reach[p]):
                if reach[q] != reach[p]:
                    seen |= 1 << kind[q]
            kind[p] = 1 + mex(seen)
    return kind


def ladder(n):
    """Positions 0..n. Position i can move to j exactly when j + 2 <= i, and 0 is solved."""
    return [(1 << max(i - 1, 0)) - 1 for i in range(n + 1)], 1


def both(a, b):
    return joined(a, b, lambda x, y: x and y)


def either(a, b):
    return joined(a, b, lambda x, y: x or y)


def joined(a, b, rule):
    """Two puzzles side by side, one of them moves at a time. Position (p,q) is p*n+q."""
    (am, ag), (bm, bg) = a, b
    n = len(bm)
    moves, goals = [], 0
    for p in range(len(am)):
        for q in range(n):
            moves.append(sum(1 << r * n + q for r in bits(am[p])) | sum(1 << p * n + r for r in bits(bm[q])))
            if rule(ag >> p & 1, bg >> q & 1):
                goals |= 1 << p * n + q
    return moves, goals


def then(a, b, start):
    """First a, then b. The solved positions of a act as the start of b, without an extra move."""
    (am, ag), (bm, bg) = a, b
    n = len(am)
    moves = [bm[start] << n if ag >> p & 1 else am[p] for p in range(n)] + [m << n for m in bm]
    return moves, bg << n | (ag if bg >> start & 1 else 0)


def join_kind(rule, m, n):
    a, b = ladder(m), ladder(n)
    if rule == "then":
        return kinds(*then(a, b, n))[m]
    return kinds(*(both if rule == "both" else either)(a, b))[m * (n + 1) + n]


def both_formula(m, n):
    if m == 0 or n == 0:
        return m + n
    if m == 1 or n == 1:
        return 1
    base = [[2, 5, 4, 5, 8, 7], [5, 3, 7, 5, 9, 7], [4, 7, 4, 7, 10, 7],
            [5, 5, 7, 5, 11, 7], [8, 9, 10, 11, 12, 13], [7, 7, 7, 7, 13, 7]]
    (a, r), (b, s) = divmod(m - 2, 6), divmod(n - 2, 6)
    return 6 * (a + b) + base[r][s]


def either_formula(m, n):
    if m == 0 or n == 0:
        return 0
    if m == 1 or n == 1:
        return max(m, n)
    if m == 2 or n == 2:
        return 2
    base = [[3, 6, 5, 6, 9, 8], [6, 4, 8, 6, 10, 8], [5, 8, 5, 8, 11, 8],
            [6, 6, 8, 6, 12, 8], [9, 10, 11, 12, 13, 14], [8, 8, 8, 8, 14, 8]]
    (a, r), (b, s) = divmod(m - 3, 6), divmod(n - 3, 6)
    return 6 * (a + b) + base[r][s]


def then_formula(m, n):
    if m == 0:
        return n
    if n == 0:
        return m
    if m == 1:
        return 1
    if m >= 3 and n == 2:
        return 4
    return n


def raw_kinds(formulas, top):
    """Kinds from 2 to top that no rule makes out of two other kinds. The rules never lower the
    larger of two kinds, apart from "either" with kind 2 and "then", so a finite range is enough."""
    made = set()
    for rule in formulas:
        for m in range(top + 1):
            for n in range(top + 1):
                k = rule(m, n)
                if k not in (m, n):
                    made.add(k)
    return [k for k in range(2, top + 1) if k not in made]


def within(factor, a, b):
    """Largest matching of two puzzles in which a move is answered by at most `factor` moves."""
    (am, ag), (bm, bg) = a, b

    def short_walks(moves):
        balls = [1 << p for p in range(len(moves))]
        for _ in range(factor):
            balls = [ball | sum_or(moves[q] for q in bits(ball)) for ball in balls]
        return balls

    def sum_or(masks):
        out = 0
        for m in masks:
            out |= m
        return out

    an, bn = short_walks(am), short_walks(bm)
    match = {(p, q) for p in range(len(am)) for q in range(len(bm)) if (ag >> p & 1) == (bg >> q & 1)}
    while True:
        good = {(p, q) for p, q in match
                if all(any((r, t) in match for t in bits(bn[q])) for r in bits(am[p]))
                and all(any((t, r) in match for t in bits(an[p])) for r in bits(bm[q]))}
        if good == match:
            return match
        match = good


def corridor(n):
    """A straight corridor, n moves from the start n to the exit 0."""
    return [0] + [1 << p for p in range(n)], 1


def least_factor(m, n):
    return next(c for c in range(1, m + n + 1) if (m, n) in within(c, corridor(m), corridor(n)))


def puzzles(n, stop, undo):
    """Every puzzle on positions 0..n-1 with start 0. With `stop`, goals have no moves.
    With `undo`, every move can be undone, apart from the last one into a goal when play stops."""
    for goals in range(1 << n):
        if undo:
            pairs = [(p, q) for p in range(n) for q in range(p, n)]
        else:
            pairs = [(p, q) for p in range(n) for q in range(n)]
        arrows = []
        for p, q in pairs:
            gp, gq = goals >> p & 1, goals >> q & 1
            if stop and gp and (gq or not undo):
                continue
            both_ways = undo and not (stop and (gp or gq))
            if undo and stop and gp:
                p, q = q, p
            arrows.append(((p, q), (q, p)) if both_ways else ((p, q),))
        for choice in range(1 << len(arrows)):
            moves = [0] * n
            for i in bits(choice):
                for p, q in arrows[i]:
                    moves[p] |= 1 << q
            yield moves, goals


def shortest(moves, goals, start=0):
    now, seen, steps = 1 << start, 1 << start, 0
    while now:
        if now & goals:
            return steps
        following = 0
        for p in bits(now):
            following |= moves[p]
        now, steps = following & ~seen, steps + 1
        seen |= now
    return None


def count_fair(n, stop, undo):
    """Number of fair types whose smallest form has exactly n positions, by shortest solution.
    A smallest form has no symmetry, so each type is met (n-1)! times with the start fixed."""
    tally = {}
    for moves, goals in puzzles(n, stop, undo):
        if closure(moves)[0] == (1 << n) - 1 and len(set(fair(moves, goals))) == n:
            k = shortest(moves, goals)
            tally[k] = tally.get(k, 0) + 1
    order = math.factorial(n - 1)
    assert all(v % order == 0 for v in tally.values())
    return {k: v // order for k, v in tally.items()}


def tight_counts(rounds):
    """Number of tight types of depth at most 0, 1, 2, ... when solved puzzles stay solved.
    A position is given by the set of types it can step into. The set is allowed when no unsolved
    member q of it can already step into all the others."""
    solved, dead = "solved", frozenset()
    types = {solved, dead}
    out = [len(types)]
    for _ in range(rounds):
        listed = list(types)
        fresh = {solved}
        for size in range(len(listed) + 1):
            for chosen in itertools.combinations(listed, size):
                n = frozenset(chosen)
                if not any(q != solved and n - {q} <= q for q in n):
                    fresh.add(n)
        types = fresh
        out.append(len(types))
    last = 2 ** len(types) - sum(2 ** len(q) for q in types if q != solved) + 1
    return out + [last], types


def s4_counts():
    """Loose types when a solved puzzle can be left, by depth 1 and 2. A component of positions that
    reach each other shows one of three color sets. It may stand on any antichain of older ones."""
    colors = [frozenset("s"), frozenset("u"), frozenset("su")]
    first = [(c, frozenset()) for c in colors]
    second = 0
    for size in (1, 2, 3):
        for below in itertools.combinations(first, size):
            for c in colors:
                if size > 1 or not c <= below[0][0]:
                    second += 1
    return len(first), second


def peg_kind(rows, hole, home):
    """Kind of peg solitaire on a triangle with one empty hole. Solved means one peg left, and with
    `home` this peg also has to stand in the hole that was empty at the start."""
    place = {(i, j): i * (i + 1) // 2 + j for i in range(rows) for j in range(i + 1)}
    jumps = []
    for i, j in place:
        for x, y in ((0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (-1, -1)):
            over, to = (i + x, j + y), (i + 2 * x, j + 2 * y)
            if to in place:
                jumps.append((1 << place[i, j] | 1 << place[over], 1 << place[to]))
    known = {}

    def solved(s):
        return s == 1 << hole if home else s & s - 1 == 0

    def seen(s):
        """Set of kinds that position s reaches, as a mask, and its own kind."""
        if s not in known:
            mask = 0
            if not solved(s):
                for taken, to in jumps:
                    if s & taken == taken and not s & to:
                        mask |= seen(s ^ taken ^ to)[0]
            own = 0 if solved(s) else 1 + mex(mask)
            known[s] = mask | 1 << own, own
        return known[s]

    return seen((1 << len(place)) - 1 - (1 << hole))[1]


def main():
    print("kind of two puzzles side by side, rows m = 0..8, columns n = 0..14")
    for rule, formula in (("both", both_formula), ("either", either_formula)):
        print(rule)
        for m in range(9):
            row = [join_kind(rule, m, n) for n in range(15)]
            assert row == [formula(m, n) for n in range(15)]
            print("%3d:" % m, " ".join("%3d" % k for k in row))
    print("first m, then n: n, except m when n = 0, 1 when m = 1, and 4 when m >= 3 and n = 2")
    for name, rules in (("both", [both_formula]), ("either", [either_formula]),
                        ("both, either", [both_formula, either_formula]),
                        ("both, either, then", [both_formula, either_formula, then_formula])):
        print("kinds up to 60 that are not joined from others by", name, ":", raw_kinds(rules, 60))
    top = 4 if "--full" in sys.argv else 3
    print("fair types with exactly n positions, total and by shortest solution")
    for stop in (True, False):
        for undo in (False, True):
            for n in range(1, top + 1):
                tally = count_fair(n, stop, undo)
                keys = sorted(tally, key=lambda k: (k is None, k))
                print("stop" if stop else "leave", "undo" if undo else "one-way", n, sum(tally.values()),
                      {("none" if k is None else k): tally[k] for k in keys})
    print("tight types of depth at most 0..4:", [x if x < 10 ** 9 else "2^%d less about 2^%d" % (x.bit_length(), (2 ** x.bit_length() - x).bit_length() - 1)
                                                 for x in tight_counts(3)[0]])
    print("loose components of depth 1 and 2 when a solved puzzle can be left:", s4_counts())
    for home in (False, True):
        print("triangle peg solitaire with 15 holes, kind by empty hole,",
              "last peg back home:" if home else "one peg left:", [peg_kind(5, h, home) for h in range(15)])


if __name__ == "__main__":
    main()
