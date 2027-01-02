"""Can all clauses of the puzzle theorem hold at the same time?

Run from the repository root:  python3 -B lab/test_all_clauses.py      (about half a minute)

A state of a box is an integer. A step flips one bit. A puzzle is a set of pairs (p, q), p != q.
Four things are decided exactly for small boxes, by listing all states.

count     Every two states with the same view are joined by idle plays, in both directions, and the
          steps that change the view are exactly the moves. This is the clause "exactly k changes
          if and only if exactly k moves", for all k and all states at once.
strict    Loops, first meaning. Two steps in a row may be exchanged when all four sides of the
          square can be played both ways. A step may be cancelled with its immediate reverse.
both      Loops, second meaning. Two steps in a row may be exchanged when both orders are legal.
space     Loops, third meaning. The plain space of arrangements. A one-way step is an edge like any
          other, and every square with four legal corners is filled.

For each meaning `reduced` asks whether two plays with the same ends agree exactly when they show
the same solution after moves that are taken back at once are removed. `literal` asks whether they
agree exactly when they show the same moves one by one, with nothing removed.

How loops are decided. All idle steps are inverted if squares force it. Then the idle part of each
view is a groupoid. A spanning forest and elimination of generators show that it has no loops. Then
plays are free words in the classes of view changing steps, where two such steps are in one class
when they are opposite sides of a square. So counting these classes is enough.
"""
import itertools, random, time


class Box:
    def __init__(self, bits, legal, law, read):
        self.bits, self.S = bits, [s for s in range(1 << bits) if legal(s)]
        L = set(self.S)
        self.r = {s: read(s) for s in self.S}
        self.pairs = [(s, s ^ (1 << i)) for s in self.S for i in range(bits) if s ^ (1 << i) in L]
        self.play = {e for e in self.pairs if law(*e)}


def find(up, x):
    while up[x] != x:
        up[x] = up[up[x]]
        x = up[x]
    return x


def reach(adj, s):
    seen, todo = {s}, [s]
    while todo:
        for y in adj.get(todo.pop(), ()):
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def count_ok(B, P, moves):
    f, g, cross, views = {}, {}, set(), {}
    for s, t in B.play:
        if B.r[s] == B.r[t]:
            f.setdefault(s, []).append(t)
            g.setdefault(t, []).append(s)
        else:
            cross.add((B.r[s], B.r[t]))
    for s in B.S:
        views.setdefault(B.r[s], []).append(s)
    return set(views) == set(P) and cross == set(moves) and all(
        len(reach(f, l[0])) == len(l) == len(reach(g, l[0])) for l in views.values())


def loops(B, meaning):
    r = B.r
    st = B.play if meaning != 'space' else B.play | {(t, s) for s, t in B.play}
    two = {e for e in st if (e[1], e[0]) in st}
    use = two if meaning == 'strict' else st
    sq = []
    for s in B.S:
        for i in range(B.bits):
            a = s ^ (1 << i)
            if (s, a) in use:
                for j in range(i + 1, B.bits):
                    b = s ^ (1 << j)
                    t = a ^ (1 << j)
                    if (s, b) in use and (a, t) in use and (b, t) in use:
                        sq.append((s, a, b, t))
    inv, more = set(two), True
    while more:
        more = False
        for s, a, b, t in sq:
            m = [e for e in ((s, a), (a, t), (s, b), (b, t)) if e not in inv]
            if len(m) == 1:
                inv.add(m[0])
                more = True
    idle = [e for e in st if r[e[0]] == r[e[1]]]
    stuck = sum(e not in inv for e in idle)
    tree, val, up, sg = {s: s for s in B.S}, {}, [0], [1]
    for s, t in idle:
        k = (min(s, t), max(s, t))
        if k not in val:
            x, y = find(tree, s), find(tree, t)
            if x != y:
                tree[x], val[k] = y, 0
            else:
                val[k] = len(up)
                up.append(len(up))
                sg.append(1)

    def name(g):
        e = 1
        while up[g] != g:
            e, g = e * sg[g], up[g]
        return g, e

    def word(path):
        w = []
        for s, t in zip(path, path[1:]):
            g, e = name(val[min(s, t), max(s, t)])
            e = e if s < t else -e
            if g and w and w[-1] == (g, -e):
                w.pop()
            elif g:
                w.append((g, e))
        while len(w) > 1 and w[0] == (w[-1][0], -w[-1][1]):
            w = w[1:-1]
        return w

    left, more = [q for q in sq if len({r[x] for x in q}) == 1], True
    while more:
        more, rest = False, []
        for s, a, b, t in left:
            w = word([s, a, t, b, s])
            if len(w) == 1:
                up[w[0][0]], more = 0, True
            elif len(w) == 2 and w[0][0] != w[1][0]:
                (g, e), (h, f) = w
                up[g], sg[g], more = h, -f * e, True
            elif w:
                rest.append((s, a, b, t))
        left = rest
    holes = len({name(g)[0] for g in range(len(up))} - {0})
    cross = [e for e in st if r[e[0]] != r[e[1]]]
    cl, mixed = {e: e for e in cross}, 0
    for s, a, b, t in sq:
        u = [e for e in ((s, a), (a, t)) if r[e[0]] != r[e[1]]]
        v = [e for e in ((s, b), (b, t)) if r[e[0]] != r[e[1]]]
        if len(u) == len(v) == 1:
            cl[find(cl, u[0])] = find(cl, v[0])
        elif u or v:
            mixed += 1
    groups = {}
    for e in cross:
        groups.setdefault(find(cl, e), []).append(e)
    out = {}
    for l in groups.values():
        k = (r[l[0][0]], r[l[0][1]])
        back = any((t, s) in two for s, t in l)
        played = any(e in B.play for e in l)
        out.setdefault(k, []).append((back, played))
    return stuck, holes, mixed, out


def verdict(B, moves, meaning):
    stuck, holes, mixed, out = loops(B, meaning)
    idle = stuck == holes == mixed == 0
    join = set(moves) | {(q, p) for p, q in moves}
    if meaning == 'space':
        reduced = idle and set(out) == join and all(len(v) == 1 for v in out.values())
        # literal: every move has a passage of its own, and no passage is played both ways
        literal = idle and set(out) == join and all(
            sorted(x[1] for x in v) == [False] * ((q, p) in moves) + [True] * ((p, q) in moves)
            for (p, q), v in out.items())
    else:
        reduced = idle and set(out) == set(moves) and all(
            [x[0] for x in v] == [(q, p) in moves] for (p, q), v in out.items())
        literal = idle and set(out) == set(moves) and all(
            [x[0] for x in v] == [False] for v in out.values())
    return dict(idle=idle, reduced=reduced, literal=literal, stuck=stuck, holes=holes)


MEANINGS = ('strict', 'both', 'space')


def report(B, moves):
    return {m: verdict(B, moves, m) for m in MEANINGS}


# ---- the box of OneLatch.lean, with its two rows and its rule for the latch -----------------------

def one_latch(names, moves, rule='latch'):
    """Plates: left row, right row, latch, button. `names[u]` is the position that plate u shows."""
    N = len(names)
    ok = [[u == v or names[u] == names[v] or (names[u], names[v]) in moves for v in range(N)]
          for u in range(N)]

    def parts(s):
        return ([u for u in range(N) if s >> u & 1], [v for v in range(N) if s >> (N + v) & 1],
                s >> 2 * N & 1, s >> (2 * N + 1) & 1)

    def legal(s):
        A, R, p, q = parts(s)
        return bool(A and R and len(R if p else A) == 1 and all(ok[u][v] for u in A for v in R)
                    and (not q or set(R) <= set(A)))

    def law(s, t):
        p, q, p2, q2 = s >> 2 * N & 1, s >> 2 * N + 1 & 1, t >> 2 * N & 1, t >> 2 * N + 1 & 1
        if rule == 'wheel':
            return (p, q) == (p2, q2) or (p2, q2) == {(0, 0): (1, 0), (1, 0): (1, 1), (1, 1): (0, 1),
                                                      (0, 1): (0, 0)}[p, q]
        if rule == 'apart' and p2 > p:      # no click while both rows agree
            return parts(s)[0] != parts(s)[1]
        return not (p > p2) or q == 1

    def plate(s):
        A, R, p, q = parts(s)
        return (R if p else A)[0]
    B = Box(2 * N + 2, legal, law, lambda s: names[plate(s)])
    B.plate = plate
    B.latch = 1 << 2 * N
    return B


def latch_weight(B):
    """+1 when the latch goes in and the shown plate changes, -1 for the reverse edge, else 0.
    Checks that it is the same for both ways around every legal square. Then no deformation in any of
    the three meanings changes the total weight of a play."""
    def w(s, t):
        if (s ^ t) != B.latch or B.plate(s) == B.plate(t):
            return 0
        return 1 if t & B.latch else -1
    L = set(B.S)
    for s in B.S:
        for i, j in itertools.combinations(range(B.bits), 2):
            a, b, t = s ^ 1 << i, s ^ 1 << j, s ^ 1 << i ^ 1 << j
            if a in L and b in L and t in L:
                assert w(s, a) + w(a, t) == w(s, b) + w(b, t)
    assert not any(w(s, t) and (t, s) in B.play for s, t in B.play)
    return w


# ---- the repaired box: a free pointer for moves that can be reversed, the latch for the others -----

def pointer_rows(N, moves, names=None):
    """Plates: left row, right row, pointer S, latch L, button B. The view is the left row while S and
    L are out. Two plates with the same name are joined like a move that can be reversed."""
    names = names or list(range(N))
    first = {}
    for u, p in enumerate(names):
        first.setdefault(p, u)
    arrows = {(first[p], first[q]) for p, q in moves} | {
        e for u, p in enumerate(names) if first[p] != u for e in ((u, first[p]), (first[p], u))}
    swing = {(u, v) for u, v in arrows if (v, u) in arrows and u < v}
    click = {(u, v) for u, v in arrows if (v, u) not in arrows}

    def parts(s):
        return ([u for u in range(N) if s >> u & 1], [v for v in range(N) if s >> (N + v) & 1],
                s >> 2 * N & 1, s >> 2 * N + 1 & 1, s >> 2 * N + 2 & 1)

    def legal(s):
        A, R, S, L, B = parts(s)
        if not A or not R or S & L or len(R if S | L else A) != 1:
            return False
        for u in A:
            for v in R:
                if u != v and not ((u, v) in swing and not L or (u, v) in click and not S):
                    return False
        if B and not set(R) <= set(A):
            return False
        return not (L and not B and A == R)

    def read(s):
        A, R, S, L, B = parts(s)
        return names[(R if S | L else A)[0]]
    return Box(2 * N + 3, legal, lambda s, t: not (s >> 2 * N + 1 & 1 and not t >> 2 * N + 1 & 1)
               or s >> 2 * N + 2 & 1, read)


def pointer_pictures(n, moves):
    """The same with two pictures of n bits. Each picture has a twin of every bit and a flag. Flag out
    means locked, and then the twins agree."""
    k = 2 * n + 1
    m = (1 << n) - 1

    def cut(s):
        return s & m, s >> n & m, s >> 2 * n & 1

    def legal(s):
        x, x2, fx = cut(s)
        y, y2, fy = cut(s >> k)
        S, L, B = s >> 2 * k & 1, s >> 2 * k + 1 & 1, s >> 2 * k + 2 & 1
        if S & L or (fy if S | L else fx) or (not fx and x != x2) or (not fy and y != y2):
            return False
        if not fx and not fy:
            if x == y:
                return not (L and not B)
            return not B and ((x, y) in moves and (
                (not L and x < y) if (y, x) in moves else not S))
        return True

    def read(s):
        return (s >> k if s >> 2 * k & 3 else s) & m
    return Box(2 * k + 3, legal, lambda s, t: not (s >> 2 * k + 1 & 1 and not t >> 2 * k + 1 & 1)
               or s >> 2 * k + 2 & 1, read)


def pointer_gates(moves):
    """One bit, with four NAND gates as loose pieces, and every rule on few pieces. `d` must be on when
    both pictures are locked, and while it is on the gates are right."""
    swing = {(0, 1), (1, 0)} <= moves

    def legal(s):
        x, x2, fx, y, y2, fy, S, L, B, d, nx, ny, a, b = (s >> i & 1 for i in range(14))
        if S & L or (fy if S | L else fx) or (not fx and x != x2) or (not fy and y != y2):
            return False
        if not fx and not fy and not d:
            return False
        if d:
            if nx == x or ny == y or a == (nx & y) or b == (x & ny):
                return False
            for g, e in ((a, (0, 1)), (b, (1, 0))):   # the gate is off when the pair is e
                if not g and (B or e not in moves or (swing and (L or e == (1, 0))) or
                              (not swing and S)):
                    return False
            if L and not B and a and b:
                return False
        return True
    return Box(14, legal, lambda s, t: not (s >> 7 & 1 and not t >> 7 & 1) or s >> 8 & 1,
               lambda s: s >> (3 if s >> 6 & 3 else 0) & 1)


# ---- the planned design with two pictures and the latch alone --------------------------------------

def planned(n, moves, swapped=False, equal=True, flag=True, button=True):
    """A picture is complete when its copy agrees and its flag is off. `swapped` asks the circuit about
    (shown, other) also while the latch is in. `equal` lets two equal pictures pass."""
    k = 2 * n + flag
    m = (1 << n) - 1

    def cut(s):
        return s & m, (s & m) == (s >> n & m) and not (flag and s >> 2 * n & 1)

    def legal(s):
        (x, cx), (y, cy) = cut(s), cut(s >> k)
        L, B = s >> 2 * k & 1, s >> 2 * k + 1 & 1
        if not (cy if L else cx) or B and not (cx and cy and x == y):
            return False
        if cx and cy:
            if x == y:
                return equal
            return ((y, x) if swapped and L else (x, y)) in moves
        return True
    return Box(2 * k + 2, legal, lambda s, t: not (s >> 2 * k & 1 and not t >> 2 * k & 1)
               or not button or s >> 2 * k + 1 & 1, lambda s: (s >> k if s >> 2 * k & 1 else s) & m)


# ---- a second, direct check of the clause "exactly k" ----------------------------------------------

def count_direct(B, P, moves, top):
    """From every state, the states that can be reached with exactly k changes, by plain search."""
    adj = {}
    for s, t in B.play:
        adj.setdefault(s, []).append(t)
    for s in B.S:
        now, ends = {s}, {B.r[s]}
        for k in range(top + 1):
            todo = list(now)
            while todo:
                x = todo.pop()
                for y in adj.get(x, ()):
                    if B.r[y] == B.r[x] and y not in now:
                        now.add(y)
                        todo.append(y)
            if now != {t for t in B.S if B.r[t] in ends}:
                return False
            now = {y for x in now for y in adj.get(x, ()) if B.r[y] != B.r[x]}
            ends = {q for p, q in moves if p in ends}
    return True


def digraphs(N):
    e = [(p, q) for p in range(N) for q in range(N) if p != q]
    for bits in range(1 << len(e)):
        yield {e[i] for i in range(len(e)) if bits >> i & 1}


def two_way(moves):
    return any((q, p) in moves for p, q in moves)


def main():
    t0, rnd = time.time(), random.Random(7)
    # 1. The box of OneLatch.lean with as many plates as positions.
    for M in digraphs(3):
        B = one_latch([0, 1, 2], M)
        assert count_ok(B, range(3), M)
        R = report(B, M)
        assert not R['strict']['idle'] and R['both']['idle'] and R['space']['idle']
        for m in ('both', 'space'):
            assert R[m]['literal'] and R[m]['reduced'] == (not two_way(M))
    print('OneLatch box, 3 positions, all 64 puzzles: counts right. Idle plays shrink in the meanings',
          'both and space, not in strict. Taking a move back is never shrunk, so the loops are wrong',
          'in every meaning for each puzzle with a move that can be reversed.')
    # The smallest case, confirmed by a weight that no deformation changes.
    M = {(0, 1), (1, 0)}
    for names, text in (([0, 1, 2], '0 to 1 and back, 3 positions'), ([0, 1, 1], 'idle round trip')):
        B = one_latch(names, M)
        w = latch_weight(B)
        u, v = (0, 1) if names[1] != names[2] else (1, 2)
        two = lambda a, b, p, q: 1 << a | 1 << 3 + b | p << 6 | q << 7
        plus = lambda a, c, b, p, q: 1 << a | 1 << c | 1 << 3 + b | p << 6 | q << 7
        half = lambda u, v: [two(u, u, 0, 0), 1 << u | 1 << 3 + u | 1 << 3 + v, two(u, v, 0, 0),
                             two(u, v, 1, 0), plus(u, v, v, 1, 0), two(v, v, 1, 0), two(v, v, 1, 1),
                             two(v, v, 0, 1), two(v, v, 0, 0)]
        walk = half(u, v) + half(v, u)[1:]
        assert all(e in B.play for e in zip(walk, walk[1:])) and walk[0] == walk[-1]
        assert sum(w(*e) for e in zip(walk, walk[1:])) == 2
        print('  %s: a closed play of %d steps with weight 2, waiting has weight 0. Views: %s' % (
            text, len(walk) - 1, [B.r[s] for s in walk]))
    # 2. Fewer positions than plates, as always in `every_puzzle`.
    for names in ([0, 0, 0], [0, 1, 1], [0, 1, 0, 0, 0]):
        for M in digraphs(max(names) + 1):
            B = one_latch(names, M)
            assert count_ok(B, set(names), M)
            assert not any(v['idle'] for v in report(B, M).values())
    print('OneLatch box with spare plates: idle closed plays that do not shrink, in every meaning.')
    # 3. The stricter rule, and the rule that forbids a click while both rows agree.
    for M in digraphs(3):
        B = one_latch([0, 1, 2], M, 'wheel')
        R = report(B, M)
        assert count_ok(B, range(3), M) and not R['both']['idle'] and R['space']['idle']
        assert not count_ok(one_latch([0, 1, 2], M, 'apart'), range(3), M)
    print('Rule Wheel: counts right, idle round of the latch shrinks in space only.')
    print('No click while both rows agree: the clause fails for k = 0 in all 64 puzzles.')
    # 4. The repaired box with rows.
    n = 0
    cases = [(N, M, None) for N in (1, 2, 3) for M in digraphs(N)]
    cases += [(3, M, [0, 1, 1]) for M in digraphs(2)] + [(3, set(), [0, 0, 0])]
    every = list(itertools.permutations(range(4), 2))
    cases += [(4, {e for e in every if rnd.random() < d}, None) for d in (.2, .4, .6, .8)
              for _ in range(6)]
    for N, M, names in cases:
        B = pointer_rows(N, M, names)
        assert count_ok(B, set(names or range(N)), M)
        assert all(v['reduced'] for v in report(B, M).values()), (N, M, names)
        n += 1
    print('Pointer and latch, rows: counts and loops right in all three meanings, %d puzzles.' % n)
    # 5. The repaired box with pictures, and with loose gates.
    for M in digraphs(2):
        for B in (pointer_pictures(1, M), pointer_gates(M)):
            assert count_ok(B, range(2), M) and count_direct(B, range(2), M, 3)
            assert all(v['reduced'] for v in report(B, M).values())
    n = 0
    for d in (.1, .3, .5, .8):
        for _ in range(3):
            M = {e for e in every if rnd.random() < d}
            B = pointer_pictures(2, M)
            assert count_ok(B, range(4), M)
            assert all(v['reduced'] for v in report(B, M).values()), M
            n += 1
    print('Pointer and latch, pictures: right for all puzzles on 1 bit, also with loose gates, and for',
          n, 'random puzzles on 2 bits.')
    # 6. The planned design.
    good = [list(digraphs(2)), [{e for e in every if rnd.random() < d} for d in (.1, .3, .5, .8)]]
    for bits in (1, 2):
        for M in good[bits - 1]:
            P = range(1 << bits)
            B = planned(bits, M)
            R = report(B, M)
            assert count_ok(B, P, M) and R['both']['literal'] and R['space']['literal']
            assert R['both']['reduced'] == R['space']['reduced'] == (not two_way(M))
            sym = all((q, p) in M for p, q in M)
            assert count_ok(planned(bits, M, swapped=True), P, M) == sym
            assert count_ok(planned(bits, M, equal=False), P, M) is False
            assert count_ok(planned(bits, M, button=False), P, M) == sym
            noflag = planned(bits, M, flag=False)
            assert count_ok(noflag, P, M)
            idle = {m: v['idle'] for m, v in report(noflag, M).items()}
            if bits == 2:
                print('  planned design without the flag,', len(M), 'moves: idle plays shrink:', idle)
    every3 = list(itertools.permutations(range(8), 2))
    M = {e for e in every3 if rnd.random() < .2}
    assert count_ok(planned(3, M), range(8), M) and count_ok(pointer_pictures(3, M), range(8), M)
    print('Planned design: counts right (1, 2, 3 bits), loops literal and not reduced. With swapped',
          'roles it plays only puzzles whose moves can all be reversed. Without an exception for equal',
          'pictures it gets stuck.')
    print('all checks passed, %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
