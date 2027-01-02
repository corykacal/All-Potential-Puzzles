"""Checks sentences on the front pages against small cases. Own code, no library of the repository.

1. Switch plates are not held: with the smallest box for all puzzles a switch can be flipped in play.
2. Switches that rest: in random boxes of plates and rods, built cube by cube, the other parts play
   exactly the machine with these switch settings.
3. Count formulas at the smallest sizes.
4. Cells that touch: which meaning of "touch" gives the right finite map.
5. Counting keys: how many cells a key needs by counting alone.
6. Night Line with at most six rows: the largest forced edit.
"""
import itertools, random, sys
from collections import deque
from math import log2


# ---------- 1. the two-picture machine for pictures of one bit and a circuit without gates ----------
def smallest_box():
    names = ["sw"] + [f"bit{a}{b}" for a in (0, 1) for b in (0, 1)] + ["p", "q", "free", "alike"]
    ix = {n: i for i, n in enumerate(names)}

    def or_equal(l, a, b):
        return [[l, (a, 1), (b, 0)], [l, (a, 0), (b, 1)]]
    F = [[("free", 1), ("alike", 1), ("sw", 1)]]
    F += or_equal(("free", 0), "p", "q")
    F += or_equal(("p", 1), "bit00", "bit01") + or_equal(("p", 0), "bit10", "bit11")
    F += or_equal(("free", 1), "bit00", "bit01") + or_equal(("free", 1), "bit10", "bit11")
    F += or_equal(("alike", 0), "bit00", "bit10")
    F = [[(ix[a], v) for a, v in c] for c in F]
    return names, ix, F


def walk(n, F, held, read, start):
    ok = lambda s: all(any(s[i] == v for i, v in c) for c in F)
    seen, todo, edges = {start}, deque([start]), set()
    while todo:
        s = todo.popleft()
        for i in range(n):
            if i in held:
                continue
            t = s[:i] + (1 - s[i],) + s[i + 1:]
            if ok(t):
                if read(s) != read(t):
                    edges.add((read(s), read(t)))
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
    return seen, edges


def check_switch():
    names, ix, F = smallest_box()
    assert len(names) == 1 + 8 and len(F) == 13
    read = lambda s: s[ix["bit10"]] if s[ix["p"]] else s[ix["bit00"]]
    rest = tuple(1 if n == "free" else 0 for n in names)
    _, off = walk(9, F, {0}, read, rest)
    _, on = walk(9, F, {0}, read, (1,) + rest[1:])
    _, loose = walk(9, F, set(), read, rest)
    assert off == set() and on == {(0, 1), (1, 0)} and loose == on
    print("1. smallest box, 9 plates and 13 rods: switch off and held gives no move;")
    print("   switch on gives the move; switch off but not held also gives the move")


# ---------- 2. boxes built from cubes ----------
def cubes(N, F):
    """Hollow, plates and rods of the box of plates and rods, as sets of cubes."""
    M = len(F)
    ch = [(c * 3)[:3] for c in F]
    window = lambda x, z: 0 <= x < 8 * M and 2 <= x % 8 <= 3 and 0 <= z <= 1
    hollow = set()
    for x in range(-N - 2, 8 * M + 2):
        for y in range(-M - 2, 3 * N + M + 2):
            for z in range(-2, N + 5):
                a = 0 <= y < 3 * N and y % 3 and -1 - y // 3 <= x <= 8 * M and -1 <= z <= 3 + N - y // 3
                b = 0 <= y <= 3 * N and y % 3 == 0 and window(x, z)
                c = y in (-1, 3 * N + 1) and 0 <= x < 8 * M and 2 <= x % 8 <= 5 and 0 <= z <= 1
                d = y <= -2 and -1 - x // 8 <= y and window(x, z)
                e = 3 * N + 2 <= y <= 3 * N + M - x // 8 and window(x, z)
                if a or b or c or d or e:
                    hollow.add((x, y, z))
    plates = []
    for i in range(N):
        s = set()
        for x in range(-1 - i, 8 * M + 1):
            for z in range(-1, 4 + N - i):
                r, m = x // 8, x % 8
                stop = [0 <= r < M and ch[r][k][0] == i for k in range(3)] if 0 <= r < M else [False] * 3
                if (x < 0 or x == 8 * M or z == -1 or z >= 2 or m >= 6 or ((m <= 1 or m >= 4) and not any(stop))
                        or (m == 0 and z == 0 and stop[0]) or (m == 5 and z == 0 and stop[1])
                        or (m in (0, 5) and z == 1 and stop[2])):
                    s.add((x, 3 * i + 1, z))
        plates.append(s)
    rods = []
    for r, c in enumerate(F):
        s = {(8 * r + 2, y, 0) for y in range(-1 - r, 3 * N + M - r + 1)}
        s |= {(8 * r + d, y, 0) for y in (-1, 3 * N + 1) for d in (3, 4)}
        if not any((i, 1 - v) in c for i, v in c):
            s |= {(8 * r + d, 3 * i + (1 if v else 2), 0) for i, v in c for d in (0, 1, 3, 4)}
        rods.append(s)
    return hollow, plates, rods


def check_rest(trials=60, seed=5):
    rnd = random.Random(seed)
    shift = lambda s, d: {(x + d[0], y + d[1], z + d[2]) for x, y, z in s}
    spots = [(p, 0, q) for p in (0, 1) for q in (0, 1)]
    boxes = pairs = 0
    for _ in range(trials):
        N, M = rnd.choice([(2, 1), (3, 1), (3, 2), (4, 2), (3, 3)])
        F = [[(rnd.randrange(N), rnd.randrange(2)) for _ in range(rnd.randint(1, 3))] for _ in range(M)]
        hollow, plates, rods = cubes(N, F)
        P = [[shift(s, (0, b, 0)) for b in (0, 1)] for s in plates]
        R = [[shift(s, d) for d in spots] for s in rods]
        assert all(q <= hollow for p in P + R for q in p)
        good = {(i, b, r, w) for i in range(N) for b in (0, 1) for r in range(M) for w in range(4)
                if not (P[i][b] & R[r][w])}
        fits = [(s, w) for s in itertools.product((0, 1), repeat=N) for w in itertools.product(range(4), repeat=M)
                if all((i, s[i], r, w[r]) in good for i in range(N) for r in range(M))]
        fitset = set(fits)
        legal = lambda s: all(any(s[i] == v for i, v in c) for c in F)
        assert {s for s, _ in fits} == {s for s in itertools.product((0, 1), repeat=N) if legal(s)}
        near = {0: (1, 2), 1: (0, 3), 2: (0, 3), 3: (1, 2)}
        for size in range(1, N):
            for held in itertools.combinations(range(N), size):
                # box: distance in visible slides with the held plates at rest; free rod slides
                for a in fits:
                    dist, dq = {a: 0}, deque([a])
                    while dq:
                        s, w = dq.popleft()
                        d = dist[s, w]
                        for r in range(M):
                            for v in near[w[r]]:
                                t = (s, w[:r] + (v,) + w[r + 1:])
                                if t in fitset and dist.get(t, 99) > d:
                                    dist[t] = d
                                    dq.appendleft(t)
                        for i in range(N):
                            if i not in held:
                                t = (s[:i] + (1 - s[i],) + s[i + 1:], w)
                                if t in fitset and dist.get(t, 99) > d + 1:
                                    dist[t] = d + 1
                                    dq.append(t)
                    log, lq = {a[0]: 0}, deque([a[0]])
                    while lq:
                        s = lq.popleft()
                        for i in range(N):
                            t = s[:i] + (1 - s[i],) + s[i + 1:]
                            if i not in held and legal(t) and t not in log:
                                log[t] = log[s] + 1
                                lq.append(t)
                    for b in fits:
                        assert dist.get(b) == log.get(b[0]), (F, held, a, b)
                        pairs += 1
        boxes += 1
    print(f"2. {boxes} random boxes of cubes, every set of resting plates, {pairs} pairs of arrangements: "
          "same least numbers of moves")


# ---------- 3. counts ----------
def check_counts():
    worst = 0
    for n in range(0, 60):
        for g in range(0, 60):
            N = 2 * n + 3 * g + 1
            lg = N.bit_length() - 1
            B, M = (lg + 1) * 2 ** lg, N * (lg + 1)
            exact = 6 * B + (45 * B + 4 * n + 3 * g + 4) + (105 * B + 10 * n + 7 * g + 3)
            assert exact <= 165 * M
            worst = max(worst, exact / M)
            assert n + (16 * n + 16 * g + 9) + (20 * n + 24 * g + 10) == 37 * n + 40 * g + 19
    print(f"3. 165 M holds for n, g below 60 (largest ratio {worst:.1f}); 3N^2+4N-8 for N = 1..4:",
          [3 * N * N + 4 * N - 8 for N in (1, 2, 3, 4)])
    # at least one of three is in: 3 plates and 1 rod. The circuit bound with the five gates
    # a'=aa, b'=bb, o=a'b', o'=oo, c'=cc, out=o'c' (six gates) is far above.
    print("   'at least one of three': rules give 3 + 1 = 4 parts, a circuit of 6 gates gives",
          37 * 3 + 40 * 6 + 19)
    for n in range(1, 13):
        # upper bound for the share of sets with at most m = floor(2^n/(3n)) short rules
        m = 2 ** n // (3 * n)
        K = 3 * m
        share = 3 * m * log2(2 * (n + K) + 1) - 2 ** n
        if n in (1, 2, 3, 4, 5, 8, 12):
            print(f"   n={n}: at most 2^({share:.1f}) of all sets have <= {m} rules")


# ---------- 4. cells that touch ----------
def faces(w, h):
    return [(x, y) for x in range(2 * w + 1) for y in range(2 * h + 1)]  # odd = open interval, even = point


def below(a, b):
    """cell a lies in the closure of cell b"""
    return a != b and all(p == q or (p % 2 == 0 and abs(p - q) == 1) for p, q in zip(a, b))


def parts(nodes, adj):
    nodes, seen, out = list(nodes), set(), []
    for s in nodes:
        if s in seen:
            continue
        comp, todo = {s}, [s]
        while todo:
            u = todo.pop()
            for v in nodes:
                if v not in comp and adj(u, v):
                    comp.add(v)
                    todo.append(v)
        seen |= comp
        out.append(frozenset(comp))
    return set(out)


def check_touch(trials=400, seed=1):
    rnd = random.Random(seed)
    allf = faces(2, 2)
    corner = lambda a, b: [(x, y) for x, y in allf if all((c == d or (c % 2 == 0 and abs(c - d) == 1))
                           for c, d in zip((x, y), a)) and all((c == d or (c % 2 == 0 and abs(c - d) == 1))
                           for c, d in zip((x, y), b))]
    wrong_a = wrong_b = 0
    small = None
    for _ in range(trials):
        legal = {f for f in allf if rnd.random() < .6}
        inc = lambda a, b: below(a, b) or below(b, a)
        meet = lambda a, b: bool(corner(a, b))
        meet_legal = lambda a, b: any(c in legal for c in corner(a, b))
        # truth: points on a grid four times as fine, straight steps that stay legal
        cell = lambda p: tuple(2 * (c // 4) + (1 if c % 4 else 0) for c in p)
        pts = {p for p in itertools.product(range(9), repeat=2) if cell(p) in legal}
        mid = lambda p, q: cell(p) in legal and cell(q) in legal and (
            cell(p) == cell(q) or below(cell(p), cell(q)) or below(cell(q), cell(p)))
        seen, truth = set(), set()
        for s in pts:
            if s in seen:
                continue
            comp, todo = {s}, [s]
            while todo:
                x, y = todo.pop()
                for dx in (-1, 0, 1):
                    for dy in (-1, 0, 1):
                        q = (x + dx, y + dy)
                        if q in pts and q not in comp and mid((x, y), q):
                            comp.add(q)
                            todo.append(q)
            seen |= comp
            truth.add(frozenset(cell(p) for p in comp))
        assert parts(legal, inc) == truth
        if parts(legal, meet) != truth:
            wrong_a += 1
        if any(meet_legal(a, b) and not inc(a, b) for a in legal for b in legal if a != b):
            wrong_b += 1
    pair = {(1, 1), (3, 3)}
    assert len(parts(pair, lambda a, b: bool(corner(a, b)))) == 1 and len(parts(pair, lambda a, b: below(a, b) or below(b, a))) == 2
    print(f"4. {trials} random plane spaces: 'one cell reaches the border of the other' always gives the right pieces;")
    print(f"   'the borders meet' joins pieces that no motion joins in {wrong_a} cases, and has edges that need two passes in {wrong_b}")
    print("   smallest case: two open squares with only an illegal corner in common")


# ---------- 5. keys ----------
def check_keys():
    grown, total = {((0, 0, 0),)}, {1: 1}
    norm = lambda s: tuple(sorted((x - min(a for a, _, _ in s), y - min(b for _, b, _ in s), z - min(c for _, _, c in s))
                                  for x, y, z in s))
    for k in range(2, 6):
        new = set()
        for s in grown:
            S = set(s)
            for x, y, z in s:
                for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
                    c = (x + d[0], y + d[1], z + d[2])
                    if c not in S:
                        new.add(norm(S | {c}))
        grown = new
        total[k] = len(new)
    for n in (1, 2, 3):
        c, have = 0, 0
        while have < 2 ** 2 ** n:
            c += 1
            have += total[c]
        print(f"5. n={n}: {2**2**n} keys, and there are {have} connected shapes with at most {c} cells; 2^n = {2**n}")


# ---------- 6. Night Line ----------
def night_width(n, allowed):
    """Least w for which edits of at most w clicks join all shortest scripts, and their number."""
    def legal(b):
        cs = tuple(i for i in range(n) if b[i] == 1)
        if cs not in allowed or any(i and b[i - 1] != 2 for i in cs):
            return False
        marks = [i + 1 < n and b[i + 1] == 1 for i in range(n) if b[i] == 2]
        run, after = 0, False
        for m in marks + [False]:
            if m:
                run += 1
            else:
                if after and run % 2:
                    return False
                run, after = 0, True
        return True
    start, goal = (0,) * n, (0,) * (n - 1) + (2,)
    dist, todo = {goal: 0}, deque([goal])
    steps = lambda b: [(b[:i] + (b[i] + d,) + b[i + 1:], (i, d)) for i in range(n) for d in (1, -1) if 0 <= b[i] + d <= 2]
    while todo:
        b = todo.popleft()
        for c, _ in steps(b):
            if c not in dist and legal(c):
                dist[c] = dist[b] + 1
                todo.append(c)
    scripts = [(start, ())]
    for _ in range(dist[start]):
        scripts = [(c, w + (m,)) for b, w in scripts for c, m in steps(b) if dist.get(c, -1) == dist[b] - 1]
    words = [w for _, w in scripts]
    def window(u, v):
        d = [i for i in range(len(u)) if u[i] != v[i]]
        return d[-1] - d[0] + 1
    done, rest, width = {words[0]}, set(words[1:]), 0
    far = {v: window(words[0], v) for v in rest}
    while rest:
        v = min(rest, key=far.get)
        width = max(width, far[v])
        rest.discard(v)
        for u in rest:
            far[u] = min(far[u], window(u, v))
    return width, len(words)


def check_night(top=6):
    for n in range(1, top + 1):
        sets = [c for k in range(2, n + 1) for c in itertools.combinations(range(n), k)
                if all(b - a > 1 for a, b in zip(c, c[1:]))]
        base = {()} | {(i,) for i in range(n)}
        rules = [base]
        for c in sets:   # shorter sets come first
            rules += [r | {c} for r in rules if all(c[:i] + c[i + 1:] in r for i in range(len(c)))]
        found = [night_width(n, r) for r in rules]
        print(f"6. {n} rows, all {len(rules)} rules: largest forced edit {max(w for w, _ in found)}, "
              f"at most {max(k for _, k in found)} shortest scripts")


if __name__ == "__main__":
    check_switch()
    check_rest()
    check_counts()
    check_touch()
    check_keys()
    check_night()
