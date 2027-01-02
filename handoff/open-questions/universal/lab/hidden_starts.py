"""Checks for puzzles with a hidden start (research/universal/hidden_start_games.md and its second reading).

Run: python3 -B lab/hidden_starts.py            about half a minute
     python3 -B lab/hidden_starts.py --long     more random cases

A game has states 0..n-1. `read[q]` is the reading of q. `menu[o]` lists the requests at the reading o, each as the
frozenset of readings that it allows next. A command is a tuple with one frozenset of outcomes per state, and the empty
set means that the command is blocked. This file has its own solver and shares no code with lab/unified/.
"""
import itertools, random, sys
from collections import Counter

NONE = frozenset()


def one(x):
    return NONE if x is None else frozenset((x,))


def answer(read, c, B, allowed):
    """The possible sets after command c, or None if c is not safe on B."""
    out = {}
    for q in B:
        if not c[q]:
            return None
        for p in c[q]:
            if read[p] not in allowed:
                return None
            out.setdefault(read[p], set()).add(p)
    return [frozenset(s) for s in out.values()]


def solve(read, cmds, menu, start):
    """Does one strategy win from the set `start`? Greatest family, by removing lost sets along parent links."""
    start = frozenset(start)
    table, todo, parents = {}, [start], {}
    while todo:
        B = todo.pop()
        if B in table:
            continue
        rows = []
        for allowed in menu[read[next(iter(B))]]:
            row = [a for c in cmds if (a := answer(read, c, B, allowed)) is not None]
            rows.append(row)
            for a in row:
                for D in a:
                    parents.setdefault(D, set()).add(B)
                    todo.append(D)
        table[B] = rows
    lost, todo = set(), list(table)
    while todo:
        B = todo.pop()
        if B in lost:
            continue
        if any(all(any(D in lost for D in a) for a in row) for row in table[B]):
            lost.add(B)
            todo.extend(parents.get(B, ()))
    return start not in lost


def fiber(read, o):
    return frozenset(q for q, r in enumerate(read) if r == o)


def star(read, cmds, menu):
    return all(any(answer(read, c, fiber(read, o), a) is not None for c in cmds) for o in range(len(menu)) for a in menu[o])


def reach(menu, o):
    seen, todo = {o}, [o]
    while todo:
        for a in menu[todo.pop()]:
            for p in a:
                if p not in seen:
                    seen.add(p)
                    todo.append(p)
    return seen


# ---------------------------------------------------------------- random games

def random_read(rnd, n, k):
    while True:
        r = sorted(rnd.randrange(k) for _ in range(n))
        if set(r) == set(range(k)):
            return tuple(r)


def random_injection(rnd, n, p):
    left = list(range(n))
    rnd.shuffle(left)
    return tuple(one(left[q]) if rnd.random() < p else NONE for q in range(n))


def fitted_injection(rnd, read, menu, p):
    """A partial injection that sends each fiber toward one reading of the menu, so that games are not all lost."""
    n, used, c = len(read), set(), [NONE] * len(read)
    for o in range(len(menu)):
        t = next(iter(rnd.choice(menu[o])))
        free = [q for q in fiber(read, t) if q not in used]
        rnd.shuffle(free)
        for q in fiber(read, o):
            if free and rnd.random() < p:
                c[q] = one(free.pop())
                used |= c[q]
    return tuple(c)


def random_menu(rnd, k, most=2):
    return [[frozenset((t,)) for t in rnd.sample(range(k), rnd.randint(1, min(k, most)))] for _ in range(k)]


# ---------------------------------------------------------------- the checks of Theorems 2 and 3

def check_fibers(rnd, runs):
    """Theorem 2(b,c) and silent moves for commands that never join two states."""
    cnt = Counter()
    for _ in range(runs):
        k, s = rnd.randint(1, 3), rnd.randint(1, 3)
        read = tuple(o for o in range(k) for _ in range(s))
        menu = random_menu(rnd, k)
        cmds = [fitted_injection(rnd, read, menu, .93) for _ in range(rnd.randint(1, 5))]
        st = star(read, cmds, menu)
        if reach(menu, 0) == set(range(k)):
            # equal fibers and readings that can be reached from home are enough
            assert solve(read, cmds, menu, fiber(read, 0)) == st
            cnt["equal fibers", st] += 1
        # unequal fibers, strongly connected
        read = random_read(rnd, 5, k)
        menu = random_menu(rnd, k)
        cmds = [fitted_injection(rnd, read, menu, .93) for _ in range(rnd.randint(1, 5))]
        st = star(read, cmds, menu)
        if all(reach(menu, o) == set(range(k)) for o in range(k)):
            if st:
                assert len({len(fiber(read, o)) for o in range(k)}) == 1
                cnt["condition forces equal fibers"] += 1
            if solve(read, cmds, menu, fiber(read, 0)):
                assert all(len(fiber(read, o)) >= len(fiber(read, 0)) for o in range(k))
                cnt["home win, home smallest"] += 1
                cnt["home win without the condition"] += not st
        # silent words before the last command never help
        for o in range(k):
            for a in menu[o]:
                direct = any(answer(read, c, fiber(read, o), a) is not None for c in cmds)
                assert silent(read, cmds, fiber(read, o), o, a) == direct
                cnt["silent", direct] += 1
    return cnt


def silent(read, cmds, B, o, allowed):
    """Can the request be met by commands that keep the reading o, followed by one last command?"""
    seen, todo = {B}, [B]
    while todo:
        B = todo.pop()
        for c in cmds:
            if answer(read, c, B, allowed) is not None:
                return True
            a = answer(read, c, B, frozenset((o,)))
            if a is not None and a[0] not in seen:
                seen.add(a[0])
                todo.append(a[0])
    return False


def from_home(read, cmds, menu, home=0):
    """Row d: compare only sets that one command per step of a shortest way home leads back onto the home fiber."""
    k = len(menu)
    dist, way, layer = {home: 0}, {}, [home]
    while layer:
        new = []
        for o in range(k):
            if o not in dist and any(a <= set(layer) for a in menu[o]):
                way[o] = next(next(iter(a)) for a in menu[o] if a <= set(layer))
                new.append(o)
        for o in new:
            dist[o] = dist[way[o]] + 1
        layer = new
    H = fiber(read, home)
    cand = {home: {H}}
    for o in sorted(way, key=dist.get):
        cand[o] = {B for D in cand[way[o]] for c in cmds
                   if len(B := frozenset(q for q in fiber(read, o) if c[q] and c[q] <= D)) == len(H)}
    K = set().union(*cand.values())
    while True:
        bad = {B for B in K if not all(any((a := answer(read, c, B, m)) is not None and all(D in K for D in a)
                                           for c in cmds) for m in menu[read[next(iter(B))]])}
        if not bad:
            return H in K, max(dist.values()), len(set().union(*cand.values()))
        K -= bad


def check_way_home(rnd, runs):
    cnt = Counter()
    while sum(v for (a, *_), v in cnt.items() if a == "way home") < runs:
        k = rnd.randint(2, 4)
        read = random_read(rnd, rnd.randint(4, 7), k)
        menu = [random_menu(rnd, k)[0] for _ in range(k)]
        good = reach(menu, 0)
        if any(0 not in reach(menu, o) for o in good) or good != set(range(k)):
            continue
        cmds = [fitted_injection(rnd, read, menu, .9) for _ in range(rnd.randint(2, 7))]
        a = solve(read, cmds, menu, fiber(read, 0))
        b, d, _ = from_home(read, cmds, menu)
        assert a == b
        cnt["way home", d, a] += 1
    return cnt


def one_path(read, cmds, menu, B, deep=0):
    """Row e with a reference that may allow several readings: one request per reading, commands with at most one
    outcome. Follow unsplit play. Win by going on longer than there are sets, or by a split into smaller sets that win."""
    assert deep <= len(read)
    seen, todo = {B}, [(B, (B,))]
    edges = {}
    while todo:
        D, _ = todo.pop()
        edges[D] = []
        for c in cmds:
            a = answer(read, c, D, menu[read[next(iter(D))]][0])
            if a is None:
                continue
            if len(a) == 1:
                edges[D].append(a[0])
                if a[0] not in seen:
                    seen.add(a[0])
                    todo.append((a[0], ()))
            else:
                assert all(len(E) < len(D) for E in a)
                if all(one_path(read, cmds, menu, E, deep + 1) for E in a):
                    return True
    # an endless unsplit path exists if some set is left after removing sets without successors
    left = set(edges)
    while True:
        bad = {D for D in left if not any(E in left for E in edges[D])}
        if not bad:
            break
        left -= bad
    return B in left


def check_one_path(rnd, runs):
    cnt = Counter()
    for _ in range(runs):
        n, k = rnd.randint(2, 6), rnd.randint(1, 3)
        k = min(k, n)
        read = random_read(rnd, n, k)
        menu = [[frozenset(rnd.sample(range(k), rnd.randint(1, k)))] for _ in range(k)]
        cmds = [tuple(one(rnd.randrange(n)) if rnd.random() < .85 else NONE for _ in range(n)) for _ in range(rnd.randint(1, 5))]
        B = fiber(read, 0)
        a = solve(read, cmds, menu, B)
        assert a == one_path(read, cmds, menu, B)
        cnt["one request per reading", a] += 1
    return cnt


# ---------------------------------------------------------------- programs with registers

class Program:
    """start: dict register -> value. moves: list of (old, new, branches). old and new have the same registers."""

    def __init__(self, start, moves):
        self.start, self.moves = start, moves
        self.regs = sorted(start, key=str)
        vals = {r: {start[r]} for r in self.regs}
        for old, new, _ in moves:
            assert set(old) == set(new)
            for r in old:
                vals[r] |= {old[r], new[r]}
        self.vals = {r: sorted(v, key=str) for r, v in vals.items()}

    def lives(self):
        """Can the player go on forever, if the keeper names a branch in every round?"""
        first = tuple(self.start[r] for r in self.regs)
        ix = {r: i for i, r in enumerate(self.regs)}
        # all moves, sorted by what they need from the register that most moves look at
        main = max(self.regs, key=lambda r: sum(r in m[0] for m in self.moves))
        by = {}
        for m in self.moves:
            by.setdefault(m[0].get(main, "any"), []).append(m)
        succ, todo, par = {}, [first], {}
        while todo:
            k = todo.pop()
            if k in succ:
                continue
            succ[k] = ([], [])
            for old, new, br in by.get(k[ix[main]], []) + by.get("any", []):
                if all(k[ix[r]] == v for r, v in old.items()):
                    d = list(k)
                    for r, v in new.items():
                        d[ix[r]] = v
                    d = tuple(d)
                    for x in br:
                        succ[k][x].append(d)
                    par.setdefault(d, set()).add(k)
                    todo.append(d)
        lost, todo = set(), list(succ)
        while todo:
            k = todo.pop()
            if k not in lost and any(all(d in lost for d in row) for row in succ[k]):
                lost.add(k)
                todo.extend(par.get(k, ()))
        return first not in lost


def random_program(rnd, n, t):
    start = {i: rnd.randrange(2) for i in range(n)}
    moves = []
    for _ in range(t):
        rs = rnd.sample(range(n), rnd.randint(1, n))
        moves.append(({r: rnd.randrange(2) for r in rs}, {r: rnd.randrange(2) for r in rs}, rnd.choice(((0,), (1,), (0, 1), (0, 1)))))
    return Program(start, moves)


def build(places, home, edges, menus, count):
    """Explicit game. places: reading -> list of tokens. edges: (command, reading, token) -> (reading, token)."""
    names = [home] + [o for o in places if o != home]
    ix = {s: i for i, s in enumerate((o, t) for o in names for t in places[o])}
    read = tuple(names.index(o) for o, _ in ix)
    cmds = [[NONE] * len(ix) for _ in range(count)]
    for (c, o, t), s in edges.items():
        cmds[c][ix[o, t]] = one(ix[s])
    return read, [tuple(c) for c in cmds], [[frozenset((names.index(p),)) for p in menus[o]] for o in names]


def few_commands(P, reset):
    """The program as a game with two commands 0 and 1. With `reset` a third command goes home from every reading and the
    keeper may ask for it everywhere. Without it all commands are partial injections and home is reached by erasing."""
    F, regs = "flag", P.regs
    toks = [(r, v) for r in regs for v in (0, 1)] + [(F, 0), (F, 1)]
    home = [(r, P.start[r]) for r in regs] + [(F, 0)]
    places, menus, e = {"home": home}, {"home": ["work"]}, {}

    def edge(c, a, b, f=lambda t: t):
        menus.setdefault(a, [])
        places.setdefault(a, toks)
        places.setdefault(b, toks)
        if b not in menus[a]:
            menus[a].append(b)
        for t in places[a]:
            s = f(t)
            if s is not None and s in places[b]:
                e[c, a, t] = (b, s)

    def take(old, new):
        def f(t):
            r, v = t
            if r == F:
                return (F, 1) if v == 0 else None
            if r in old:
                return (r, new[r]) if old[r] == v else None
            return t
        return f
    edge(1, "home", "work")
    edge(0, "work", ("try", 0, 0))
    edge(1, "work", "other")
    edge(0, "other", ("try", 1, 0))
    for x in (0, 1):
        for i, (old, new, br) in enumerate(P.moves):
            a, b = ("try", x, i), ("try", x, i + 1)
            edge(0, a, b)
            edge(1, a, b, take(old, new) if x in br else lambda t: None)
        edge(x, ("try", x, len(P.moves)), "join", lambda t: t if t[0] != F else ((F, 0) if t[1] else None))
    edge(0, "join", "work")
    if not reset:
        edge(1, "other", ("erase", 0))
        for i, r in enumerate(regs):
            b = ("erase", i + 1) if i + 1 < len(regs) else "home"
            for v in (0, 1):
                edge(v, ("erase", i), b, lambda t: t if t[0] != r else ((r, P.start[r]) if t[1] == v else None))
    else:
        for o in list(places):
            if "home" not in menus[o]:
                menus[o].append("home")
            for t in places[o]:
                e[2, o, t] = ("home", (t[0], 0 if t[0] == F else P.start[t[0]]))
    return build(places, "home", e, menus, 3 if reset else 2)


def two_with_reset(read, cmds, menu, home=0):
    """Polynomial test for two commands when every reading other than home also has the request {home}."""
    single = {}

    def onward(S):
        """Outcomes of S for the only request that does not go home: a set, True if play can only go home, None if lost."""
        o = read[next(iter(S))]
        far = [a for a in menu[o] if a != frozenset((home,))]
        back = [answer(read, c, S, frozenset((home,))) is not None for c in cmds]
        if not any(back) or len(far) > 1:
            return None
        if not far:
            return True
        for c in cmds:
            a = answer(read, c, S, far[0])
            if a is not None:
                return a[0]
        return None
    pairs = {frozenset(p) for o in range(len(menu)) if o != home for p in itertools.combinations_with_replacement(fiber(read, o), 2)}
    step = {}
    for S in pairs:
        a = onward(S)
        step[S] = None if a is None else [] if a is True else [frozenset(p) for p in itertools.combinations_with_replacement(a, 2)]
    good = {S for S in pairs if step[S] is not None}
    while True:
        bad = {S for S in good if any(T not in good for T in step[S])}
        if not bad:
            break
        good -= bad
    for a in menu[home]:
        ok = False
        for c in cmds:
            r = answer(read, c, fiber(read, home), a)
            if r is not None:
                B = r[0]
                ok |= read[next(iter(B))] == home or all(frozenset(p) in good for p in itertools.combinations_with_replacement(B, 2))
        if not ok:
            return False
    return True


def check_few_commands(rnd, runs):
    cnt = Counter()
    for _ in range(runs):
        P = random_program(rnd, rnd.randint(1, 3), rnd.randint(2, 6))
        a = P.lives()
        for reset in (False, True):
            read, cmds, menu = few_commands(P, reset)
            assert len(cmds) == (3 if reset else 2)
            if not reset:
                for c in cmds:
                    hit = [q for s in c for q in s]
                    assert len(hit) == len(set(hit))
                assert all(reach(menu, o) == set(range(len(menu))) for o in range(len(menu)))
            assert solve(read, cmds, menu, fiber(read, 0)) == a
        cnt["program on two and three commands", a] += 1
    for _ in range(runs * 10):
        n, k = rnd.randint(2, 7), rnd.randint(1, 3)
        k = min(n, k)
        read = random_read(rnd, n, k)
        menu = [[frozenset((t,)) for t in rnd.sample(range(k), rnd.randint(1, k))] for _ in range(k)]
        for o in range(1, k):
            if frozenset((0,)) not in menu[o]:
                menu[o].append(frozenset((0,)))
        cmds = []
        for _ in range(2):
            way = [next(iter(rnd.choice(menu[o]))) for o in range(k)]
            cmds.append(tuple(one(rnd.choice(sorted(fiber(read, way[read[q]])))) if rnd.random() < .93 else NONE for q in range(n)))
        a = solve(read, cmds, menu, fiber(read, 0))
        assert a == two_with_reset(read, cmds, menu)
        cnt["two commands with reset", a] += 1
    return cnt


def exact_return(P):
    """Theorem 4 for the program P. The state of play is the reading and the sum of all flips, as a bit mask."""
    bit, N = {}, 0
    for r in P.regs:
        for v in P.vals[r]:
            bit[r, v] = 1 << N
            N += 1
    for t in range(len(P.moves)):
        bit["t", t] = 1 << N
        N += 1

    def vec(d):
        s = 0
        for r, v in d.items():
            s ^= bit[r, v]
        return s
    R = P.regs

    def rows(o):
        """Requests at o, each as (next reading, list of flips)."""
        if o == "home":
            return [("work", [vec(P.start)])]
        if o == "work":
            return [(("mid", x), [bit["t", t] for t, m in enumerate(P.moves) if x in m[2]]) for x in (0, 1)] + [(("full", len(R)), [0])]
        if o[0] == "mid":
            return [("work", [bit["t", t] ^ vec(a) ^ vec(b) for t, (a, b, _) in enumerate(P.moves)]),
                    (("part", len(R)), [bit["t", t] ^ vec(a) for t, (a, b, _) in enumerate(P.moves)])]
        kind, k = o
        if k == 0:
            return [("home", [0])]
        own = [bit[R[k - 1], v] for v in P.vals[R[k - 1]]]
        return [((kind, k - 1), own if kind == "full" else own + [0])]
    table, todo, par = {}, [("home", 0)], {}
    while todo:
        x = todo.pop()
        if x in table:
            continue
        o, s = x
        table[x] = None if o == "home" and s else [[(p, s ^ v) for v in vs] for p, vs in rows(o)]
        for row in table[x] or ():
            for y in row:
                par.setdefault(y, set()).add(x)
                todo.append(y)
    lost, todo = set(), list(table)
    while todo:
        x = todo.pop()
        if x not in lost and (table[x] is None or any(all(y in lost for y in row) for row in table[x])):
            lost.add(x)
            todo.extend(par.get(x, ()))
    return ("home", 0) not in lost


def check_exact(rnd, runs):
    cnt = Counter()
    for _ in range(runs):
        P = random_program(rnd, rnd.randint(1, 3), rnd.randint(2, 5))
        a = P.lives()
        assert exact_return(P) == a
        cnt["exact return", a] += 1
    return cnt


# ---------------------------------------------------------------- row f and the clock program

def check_silent_machine(rnd, runs):
    """Row f: a one-tape machine hidden in silent commands. The keeper asks once for the other reading."""
    cnt = Counter()
    for _ in range(runs):
        n, nq = rnd.randint(1, 3), rnd.randint(2, 3)
        delta = {(q, s): (rnd.randrange(nq), rnd.randrange(2), rnd.choice((-1, 0, 1))) for q in range(nq - 1) for s in (0, 1)}
        tape = tuple(rnd.randrange(2) for _ in range(n))
        conf, seen = (0, 0, tape), set()
        while conf not in seen and conf[0] != nq - 1:
            seen.add(conf)
            q, p, tp = conf
            q2, s2, d = delta[q, tp[p]]
            if not 0 <= p + d < n:
                break
            conf = (q2, p + d, tp[:p] + (s2,) + tp[p + 1:])
        accepts = conf[0] == nq - 1
        toks = [("h", q, p) for q in range(nq) for p in range(n)] + [("c", p, s) for p in range(n) for s in (0, 1)]
        ix = {t: i for i, t in enumerate(toks)}
        z = len(toks)
        read = (0,) * z + (1,)
        cmds = [tuple(one(ix["h", 0, 0] if t[0] == "h" else ix["c", t[1], tape[t[1]]]) for t in toks) + (NONE,)]
        for (q, s), (q2, s2, d) in delta.items():
            for p in range(n):
                if 0 <= p + d < n:
                    def f(t):
                        if t[0] == "h":
                            return ix["h", q2, p + d] if t[1:] == (q, p) else None
                        return ix[t] if t[1] != p else ix["c", p, s2] if t[2] == s else None
                    cmds.append(tuple(one(f(t)) for t in toks) + (NONE,))
        cmds.append(tuple(NONE if t[0] == "h" and t[1] != nq - 1 else one(z) for t in toks) + (NONE,))
        cmds.append((NONE,) * z + (one(0),))
        ok = silent(read, cmds, fiber(read, 0), 0, frozenset((1,))) and silent(read, cmds, fiber(read, 1), 1, frozenset((0,)))
        assert ok == accepts
        cnt["silent machine", accepts] += 1
    return cnt


def clock_program(delta, accept, word, c):
    """Does the one-tape machine `delta` accept `word` within N^c - 1 steps, N = len(word)? A program with one control
    register and 2c digits to base N. Every transition touches the control and at most one digit, so there are O(N)
    transitions for fixed c. A cell holds a letter or a pair (state, letter). The machine waits after accepting and
    accepts at cell 0. '#' stands left of cell 0 and '_' is the blank."""
    N, moves = len(word), []
    both = (0, 1)
    letters = ["_", "0", "1"]
    states = sorted({q for q, _ in delta} | {v[0] for v in delta.values()} | {accept})
    cells = letters + [(q, a) for q in states for a in letters]

    def after(l, m, r):
        """Content of a cell after one step, from its old neighbourhood. None if the machine is stuck there."""
        def act(x):
            return None if isinstance(x, str) else (x[0], x[1], 0) if x[0] == accept else delta.get(x)
        if not isinstance(m, str):
            a = act(m)
            if a is None:
                return None
            return (a[0], a[1]) if a[2] == 0 else a[1]
        for x, d in ((l, 1), (r, -1)):
            a = act(x)
            if a is not None and a[2] == d:
                return (a[0], m)
        return m

    def go(a, b, br=both, reg=None, v=None, w=None):
        old, new = {"ctl": a}, {"ctl": b}
        if reg is not None:
            old[reg], new[reg] = v, w
        moves.append((old, new, br))
    rule = {}
    for l in ["#"] + cells:
        for m in cells:
            for r in cells:
                if sum(not isinstance(x, str) for x in (l, m, r)) <= 1 and (s := after(l, m, r)) is not None:
                    rule.setdefault(s, []).append((l, m, r))
    go("yes", "yes")
    for s in cells:
        # time 0: all digits of the time are 0, then compare with the word
        go(("claim", s), ("zero", s, 0))
        for j in range(c):
            go(("zero", s, j), ("zero", s, j + 1), both, ("t", j), 0, 0)
        go(("zero", s, c), ("near", s, c - 1))
        for j in range(c - 1, 0, -1):
            go(("near", s, j), ("near", s, j - 1), both, ("i", j), 0, 0)
            if s == "_":
                for v in range(1, N):
                    go(("near", s, j), "yes", both, ("i", j), v, v)
        for v in range(N):
            if s == ((0, word[0]) if v == 0 else word[v]):
                go(("near", s, 0), "yes", both, ("i", 0), v, v)
        # a later time: name the three cells before, lower the time, let the keeper choose one of them
        for tr in rule.get(s, ()):
            go(("claim", s), ("lower", tr, 0))
    for tr in {t for ts in rule.values() for t in ts}:
        for j in range(c):
            for v in range(1, N):
                go(("lower", tr, j), ("ask", tr), both, ("t", j), v, v - 1)
            go(("lower", tr, j), ("lower", tr, j + 1), both, ("t", j), 0, N - 1)
        go(("ask", tr), ("claim", tr[1]), (0,))
        go(("ask", tr), ("side", tr), (1,))
        go(("side", tr), ("left", tr[0], 0), (0,))
        go(("side", tr), ("right", tr[2], 0), (1,))
    for s in ["#"] + cells:
        for j in range(c):
            for v in range(1, N):
                if s != "#":
                    go(("left", s, j), ("claim", s), both, ("i", j), v, v - 1)
                    go(("right", s, j), ("claim", s), both, ("i", j), v - 1, v)
            go(("left", s, j), ("left", s, j + 1), both, ("i", j), 0, N - 1)
            go(("right", s, j), ("right", s, j + 1), both, ("i", j), N - 1, 0)
    go(("left", "#", c), "yes")
    go(("right", "_", c), "yes")
    start = {"ctl": None}
    for j in range(c):
        start["t", j], start["i", j] = N - 1, 0
    out = []
    for a in letters:
        P = Program({**start, "ctl": ("claim", (accept, a))}, moves)
        out.append(P)
    return out


def run_machine(delta, accept, word, steps):
    q, p, tape = 0, 0, dict(enumerate(word))
    for _ in range(steps):
        if q == accept:
            break
        a = delta.get((q, tape.get(p, "_")))
        if a is None:
            return False
        q, tape[p], d = a
        p += d
        if p < 0:
            return False
    return q == accept and p == 0


def check_clock(rnd, runs):
    cnt = Counter()
    while sum(cnt.values()) < runs or min(cnt["clock program", True, c] for c in (1, 2)) < 2:
        c = rnd.choice((1, 1, 2))
        N = rnd.randint(3, 4) if c == 1 else rnd.randint(2, 3)
        nq = rnd.randint(2, 3)
        delta = {(q, a): (rnd.randint(0, nq - 1), rnd.choice("01"), rnd.choice((-1, 0, 1))) for q in range(nq - 1) for a in "_01" if rnd.random() < .95}
        word = "".join(rnd.choice("01") for _ in range(N))
        a = run_machine(delta, nq - 1, word, N ** c - 1)
        if not a and rnd.random() < .8:
            continue
        P = clock_program(delta, nq - 1, word, c)
        assert any(p.lives() for p in P) == a, (delta, word, c)
        assert len(P[0].regs) == 2 * c + 1 and all(len(o) <= 2 for o, _, _ in P[0].moves)
        cnt["clock program", a, c] += 1
    return cnt


# ---------------------------------------------------------------- the same state at every return to a reading

def everywhere(read, cmds, menu, home=0):
    """Play from home where every concealed start must be back at its old place whenever a reading comes back. The state
    of play is the reading and, for each reading seen so far, the places of all starts at the first visit."""
    H = tuple(sorted(fiber(read, home)))
    first = (home, ((home, H),))
    table, todo = {}, [first]
    while todo:
        x = todo.pop()
        if x in table:
            continue
        o, known = x
        at = dict(known)
        rows = []
        for a in menu[o]:
            row = []
            for c in cmds:
                if all(len(c[q]) == 1 for q in at[o]):
                    im = tuple(next(iter(c[q])) for q in at[o])
                    t = next(iter(a))
                    if all(read[p] == t for p in im) and at.get(t, im) == im:
                        row.append((t, tuple(sorted({**at, t: im}.items()))))
            rows.append(row)
            todo += row
        table[x] = rows
    good = set(table)
    while True:
        bad = {x for x in good if any(not any(y in good for y in row) for row in table[x])}
        if not bad:
            return first in good
        good -= bad


def assignment(read, cmds, menu, home=0):
    """One map per reading, fixed in advance, with a command for every request that carries map to map."""
    k, H = len(menu), sorted(fiber(read, home))
    maps = [[tuple(H)] if o == home else list(itertools.product(sorted(fiber(read, o)), repeat=len(H))) for o in range(k)]
    return any(all(any(all(c[q] == one(p) for q, p in zip(pick[o], pick[next(iter(a))])) for c in cmds)
                   for o in range(k) for a in menu[o]) for pick in itertools.product(*maps))


def coloring(n, edges):
    """Three states per vertex. Every edge can be asked for in both directions, and two commands turn the three states."""
    read = tuple(v for v in range(n) for _ in range(3))
    menu = [[frozenset((w,)) for w in range(n) if (v, w) in edges or (w, v) in edges] for v in range(n)]
    cmds = []
    for v in range(n):
        for a in menu[v]:
            for d in (1, 2):
                cmds.append(tuple(one(3 * next(iter(a)) + (q % 3 + d) % 3) if q // 3 == v else NONE for q in range(3 * n)))
    return read, cmds, menu


def check_everywhere(rnd, runs):
    cnt = Counter()
    while sum(cnt.values()) < runs:
        k = rnd.randint(1, 3)
        read = random_read(rnd, rnd.randint(k, 6), k)
        menu = random_menu(rnd, k)
        if any(reach(menu, o) != set(range(k)) for o in range(k)):
            continue
        cmds = []
        for _ in range(rnd.randint(1, 5)):
            way = [next(iter(rnd.choice(menu[o]))) for o in range(k)]
            cmds.append(tuple(one(rnd.choice(sorted(fiber(read, way[read[q]])))) if rnd.random() < .95 else NONE for q in range(len(read))))
        a = everywhere(read, cmds, menu)
        assert a == assignment(read, cmds, menu)
        cnt["same state at every return", a] += 1
    for n in range(2, 6):
        pairs = list(itertools.combinations(range(n), 2))
        for m in range(n - 1, len(pairs) + 1):
            for edges in itertools.combinations(pairs, m):
                g = coloring(n, set(edges))
                if len(reach(g[2], 0)) < n or (n == 5 and m not in (4, 9, 10)):
                    continue
                three = any(all(x[v] != x[w] for v, w in edges) for x in itertools.product(range(3), repeat=n))
                assert everywhere(*g) == three
                cnt["three colors", three] += 1
    return cnt


def check_examples():
    # three states are enough for a delayed failure if the keeper allows two readings
    both = [[frozenset((0, 1))], [frozenset((0, 1))]]
    read, cmds = (0, 0, 1), [(one(0), NONE, NONE), (NONE, one(1), NONE), (one(2), one(1), NONE)]
    assert solve(read, cmds, both, {0}) and solve(read, cmds, both, {1}) and not solve(read, cmds, both, {0, 1})
    assert answer(read, cmds[2], {0, 1}, both[0][0]) is not None
    # a known start can win although the condition on whole fibers fails
    read, cmds = (0, 0, 1, 1), [(one(2), one(3), one(0), NONE), (NONE, NONE, NONE, one(0))]
    menu = [[frozenset((1,))], [frozenset((0,))]]
    assert solve(read, cmds, menu, {0}) and solve(read, cmds, menu, {1}) and not star(read, cmds, menu)
    assert not solve(read, cmds, menu, {0, 1})
    # one command per request: the player always returns, but two ways to one reading leave two different sets
    read, cmds = (0, 1, 1), [(one(1), one(0), one(0)), (one(2), NONE, NONE)]
    assert {p for c in cmds for p in c[0]} == {1, 2} and all(cmds[0][p] == one(0) for p in (1, 2))
    return Counter({"examples": 3})


def main():
    big = 10 if "--long" in sys.argv else 1
    rnd = random.Random(20)
    for f, n in ((check_fibers, 4000), (check_way_home, 1500), (check_one_path, 4000), (check_few_commands, 300),
                 (check_exact, 400), (check_silent_machine, 300), (check_clock, 24), (check_everywhere, 3000)):
        c = f(rnd, n * big)
        print(f.__name__, {" ".join(map(str, k)) if isinstance(k, tuple) else k: v for k, v in sorted(c.items(), key=str)}, flush=True)
    print("check_examples", dict(check_examples()))


if __name__ == "__main__":
    main()
