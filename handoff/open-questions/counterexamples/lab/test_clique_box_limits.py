"""Limits of the clique box of research/universal/universal_puzzle_prior.md, tested from the written rules.

Run from the repository root: python3 lab/test_clique_box_limits.py
The code shares nothing with lab/clique_box_check.py. Every rule is a list of (piece, value).
It checks
1. plays with exactly k changes of the reading between every two hidden states, chain and balanced split;
2. what goes wrong when switches are moved during play, and when the start of the puzzle play is not named;
3. the true number of hidden moves before one change of the reading;
4. a box with two switches for all puzzles on three positions when each puzzle brings its own names;
5. a box with two copies of the positions, where every hidden state is a few moves from every change;
6. a box with few pieces when rules may have any width;
7. small cases in which the hidden work is below log_w n;
8. three face mazes of side 3 that are simple paths: the legal cells of the cube never contain a ring.
"""
from itertools import combinations, permutations, product
from math import ceil, log
import random


def depth(n):
    """Least d with 3 * 2^d >= n."""
    d = 0
    while 3 * 2 ** d < n:
        d += 1
    return d


def at_least_one(leaves, split, first):
    """Rules for 'one of the leaves is on' on at most three pieces. New pieces get the numbers first, first+1, ..."""
    n, rules, new = len(leaves), [], [first]
    if n <= 3:
        return [[(x, 1) for x in leaves]], 0
    if split == "chain":
        rules.append([(leaves[0], 1), (leaves[1], 1), (first, 1)])
        for i in range(2, n - 2):
            rules.append([(first + i - 2, 0), (leaves[i], 1), (first + i - 1, 1)])
        rules.append([(first + n - 4, 0), (leaves[-2], 1), (leaves[-1], 1)])
        return rules, n - 3

    def node(part):
        if len(part) == 1:
            return part[0]
        h = (len(part) + 1) // 2
        a, b = node(part[:h]), node(part[h:])
        y = new[0]
        new[0] += 1
        rules.append([(y, 0), (a, 1), (b, 1)])
        return y
    p = (n + 2) // 3
    q = p + (n - p + 1) // 2
    rules.append([(node(part), 1) for part in (leaves[:p], leaves[p:q], leaves[q:])])
    return rules, new[0] - first


def legal_states(pieces, rules):
    """All states (tuples) that meet all rules, by assigning the pieces in order."""
    due = [[] for _ in range(pieces)]
    for r in rules:
        due[max(p for p, _ in r)].append(r)
    states = [()]
    for i in range(pieces):
        states = [s for t in states for s in (t + (0,), t + (1,))
                  if all(any(s[p] == v for p, v in r) for r in due[i])]
    return states


def neighbours(states):
    index = {s: i for i, s in enumerate(states)}
    return [[index[t] for j in range(len(s)) if (t := s[:j] + (1 - s[j],) + s[j + 1:]) in index] for s in states]


def exact(states, reading, N, edges, K):
    """For every state s, every state t and every k <= K: play with exactly k changes iff walk with exactly k steps."""
    near = neighbours(states)
    if set(reading) != set(range(N)):
        return False
    comp, c = [-1] * len(states), 0
    for s in range(len(states)):
        if comp[s] < 0:
            comp[s], todo = c, [s]
            while todo:
                a = todo.pop()
                for b in near[a]:
                    if reading[a] == reading[b] and comp[b] < 0:
                        comp[b] = c
                        todo.append(b)
            c += 1
    members = [0] * c
    for s, k in enumerate(comp):
        members[k] |= 1 << s
    turns = [0] * c
    for a in range(len(states)):
        for b in near[a]:
            if reading[a] != reading[b]:
                turns[comp[a]] |= 1 << comp[b]
    shown = [0] * N
    for s, r in enumerate(reading):
        shown[r] |= 1 << s
    for s in range(len(states)):
        plays, walks = 1 << comp[s], {reading[s]}
        for k in range(K + 1):
            reached = 0
            for j in range(c):
                if plays >> j & 1:
                    reached |= members[j]
            wanted = 0
            for r in walks:
                wanted |= shown[r]
            if reached != wanted:
                return False
            nxt = 0
            for j in range(c):
                if plays >> j & 1:
                    nxt |= turns[j]
            plays = nxt
            walks = {v for u in walks for v in range(N) if (min(u, v), max(u, v)) in edges}
    return True


def clique_box(N, split):
    """Pieces: positions 0..N-1, then chain or tree pieces. Switch rules are returned with their switch."""
    rest, hidden = at_least_one(list(range(N)), split, N)
    return N + hidden, [((u, v), [(u, 0), (v, 0)]) for u, v in combinations(range(N), 2)], rest


def setting(box, edges):
    pieces, switched, rest = box
    return legal_states(pieces, [r for pair, r in switched if pair not in edges] + rest)


def hidden_work(states, reading, start=lambda s: True):
    """Most still moves that are needed before the best change from a state (that passes start) to a neighbour reading."""
    near, worst = neighbours(states), 0
    fibre = {}
    for s, r in enumerate(reading):
        fibre.setdefault(r, []).append(s)
    for u in fibre:
        for v in {reading[b] for a in fibre[u] for b in near[a]} - {u}:
            far = {a: 0 for a in fibre[u] if any(reading[b] == v for b in near[a])}
            todo = list(far)
            for a in todo:
                for b in near[a]:
                    if reading[b] == u and b not in far:
                        far[b] = far[a] + 1
                        todo.append(b)
            assert len(far) == len(fibre[u])
            worst = max([worst] + [d for a, d in far.items() if start(states[a])])
    return worst


def graphs(N):
    pairs = list(combinations(range(N), 2))
    for m in range(1 << len(pairs)):
        yield {p for i, p in enumerate(pairs) if m >> i & 1}


def least(N):
    return lambda s: next(i for i in range(N) if s[i])


# 1. exact plays
for split in ("chain", "balanced"):
    for N in range(1, 6):
        box = clique_box(N, split)
        count = 0
        for E in graphs(N):
            S = setting(box, E)
            assert exact(S, [least(N)(s) for s in S], N, E, 6)
            count += 1
        rules = len(box[1]) + len(box[2])
        if N >= 3:
            assert box[0] == 2 * N - 3 and rules == N * (N - 1) // 2 + N - 2
        print(f"{split}: N={N}, {count} graphs, {box[0]} pieces, {rules} rules, every hidden start and end, k=0..6 exact")
rng = random.Random(1)
for split in ("chain", "balanced"):
    for N, tries in ((6, 40), (7, 12)):
        box = clique_box(N, split)
        for t in range(tries):
            E = {p for p in combinations(range(N), 2) if rng.random() < (0, 1, .2, .4, .6, .8)[t % 6]}
            S = setting(box, E)
            assert exact(S, [least(N)(s) for s in S], N, E, 6)
        print(f"{split}: N={N}, {tries} graphs with the empty and the complete one, k=0..6 exact")

# 2. switches moved during play, and the isolated position
for N in range(2, 5):
    pairs = list(combinations(range(N), 2))
    rest, hidden = at_least_one(list(range(N)), "chain", N)
    total = N + hidden
    rules = [[(u, 0), (v, 0), (total + i, 1)] for i, (u, v) in enumerate(pairs)] + rest
    S = legal_states(total + len(pairs), rules)
    R = [least(N)(s) for s in S]
    assert exact(S, R, N, set(pairs), 3)
    assert not exact(S, R, N, set(), 3)
print("switches moved during play: for N=2,3,4 the box is always the complete puzzle")
S = setting(clique_box(4, "chain"), {(0, 1)})
R = [least(4)(s) for s in S]
near = neighbours(S)
assert all(R[b] == 2 for a in range(len(S)) if R[a] == 2 for b in near[a])
print("four positions, one move 0-1: the puzzle has a play with one move, and no state that reads 2 has one")

# 3. hidden work
print("hidden moves before one change, complete puzzle: N, chain and balanced from any state, chain and balanced from one position on")
for N in range(4, 10):
    E, row = set(combinations(range(N), 2)), []
    for one in (False, True):
        for split in ("chain", "balanced"):
            S = setting(clique_box(N, split), E)
            row.append(hidden_work(S, [least(N)(s) for s in S], (lambda s: sum(s[:N]) == 1) if one else lambda s: True))
    assert row[0] == row[1] == 2 * N - 4 and row[2] == N - 2 and row[3] <= 2 * depth(N) + 1
    print("  ", N, *row)
for N in range(4, 6):
    for split in ("chain", "balanced"):
        a = b = 0
        for E in graphs(N):
            S = setting(clique_box(N, split), E)
            R = [least(N)(s) for s in S]
            a = max(a, hidden_work(S, R))
            b = max(b, hidden_work(S, R, lambda s: sum(s[:N]) == 1))
        print(f"   worst over all graphs, N={N}, {split}: {a} from any state, {b} from one position on")

# 4. three positions, two switches, free names
found = set()
for a, b in product((0, 1), repeat=2):
    # not(0 and 1) unless a; not(0 and 2) unless b; not(1 and 2) unless b; one of the three is on
    E = {p for p, on in (((0, 1), a), ((0, 2), b), ((1, 2), b)) if on}
    S = setting(clique_box(3, "chain"), E)
    for name in permutations(range(3)):
        F = {tuple(sorted((name[u], name[v]))) for u, v in E}
        assert exact(S, [name[least(3)(s)] for s in S], 3, F, 4)
        found.add(frozenset(F))
assert len(found) == 8
print("three positions: two switches and three pieces give all 8 puzzles when each puzzle brings its own names")


# 5. two copies
def two_copies(N):
    leaves = [x for u in range(N) for x in (u, N + u)]
    rest, hidden = at_least_one(leaves, "balanced", 2 * N)
    rest += [[(c + u, 0), (c + v, 0)] for c in (0, N) for u, v in combinations(range(N), 2)]
    switched = [((min(u, v), max(u, v)), [(u, 0), (N + v, 0)]) for u in range(N) for v in range(N) if u != v]
    return 2 * N + hidden, switched, rest


def first_copy(N):
    return lambda s: next(i for i in range(2 * N) if s[i]) % N


for N in range(2, 11):
    box, worst, count = two_copies(N), 0, 0
    assert box[0] == 4 * N - 3 and len(box[1]) + len(box[2]) == 2 * N * (N - 1) + 2 * N - 2
    family = graphs(N) if N <= 5 else [
        {p for p in combinations(range(N), 2) if rng.random() < q} for q in (0, 1, .3, .7)]
    for E in family:
        S = setting(box, E)
        R = [first_copy(N)(s) for s in S]
        assert exact(S, R, N, E, 5)
        worst = max(worst, hidden_work(S, R))
        count += 1
    bound = 4 * depth(2 * N) + 2
    assert worst <= bound
    print(f"two copies: N={N}, {count} graphs exact, {box[0]} pieces, at most {worst} hidden moves from any state (bound {bound})")

# 6. rules of any width
for N in range(1, 6):
    b = 0
    while 2 ** b < N:
        b += 1
    words = {}
    for u in range(N):
        w = tuple(u >> i & 1 for i in range(b))
        words[w + (sum(w) % 2,)] = u
    allw = list(product((0, 1), repeat=b + 1))
    for E in graphs(N):
        S, R = [], []
        for x in allw:
            for y in allw:
                for lock in ((0, 0), (1, 0), (1, 1)):
                    p, q = words.get(x), words.get(y)
                    if lock == (0, 0):
                        good, r = p is not None, p
                    elif lock == (1, 1):
                        good, r = q is not None, q
                    else:
                        good = None not in (p, q) and (p == q or (min(p, q), max(p, q)) in E)
                        r = p
                    if good:
                        S.append(x + y + lock)
                        R.append(r)
        assert exact(S, R, N, E, 4)
    print(f"rules of any width: N={N}, all graphs exact with {2 * b + 4} pieces")
def independent(pieces):
    """Most states no two of which differ in one piece."""
    V = list(range(1 << pieces))

    def best(free):
        if not free:
            return 0
        v = free[0]
        return max(1 + best([w for w in free[1:] if bin(v ^ w).count("1") > 1]), best(free[1:]))
    return best(V)


assert [independent(d) for d in (1, 2, 3, 4)] == [1, 2, 4, 8]
print("a puzzle without moves on N positions needs d pieces with N <= 2^(d-1): checked for d=1..4")

# 7. hidden work below log_w n: visible pieces never all on, one single rule or the tree of hidden_work_iff
for w, n in ((2, 2), (3, 3), (4, 4)):
    S = legal_states(n, [[(i, 0) for i in range(n)]])
    only = {tuple(int(i != j) for i in range(n)) for j in range(n)}
    assert only <= set(S)
    print(f"{n} visible pieces never all on, one rule on {w} pieces: no hidden piece at all, but log_{w} {n} = 1")
print("exact least hidden work r for rules on w pieces, n <= (w-1)^(r+1)+1, against log_w n:")
for w in (3, 4):
    for n in (w, (w - 1) ** 2 + 1, (w - 1) ** 3 + 1, (w - 1) ** 4 + 1):
        r = 0
        while (w - 1) ** (r + 1) + 1 < n:
            r += 1
        print(f"   w={w} n={n}: r={r}, log={log(n) / log(w):.2f}")

# 8. three path mazes of side 3
def neighbours3(c):
    i, j = divmod(c, 3)
    return [x for x, ok in ((c - 3, i > 0), (c + 3, i < 2), (c - 1, j > 0), (c + 1, j < 2)) if ok]


paths = []
for size in range(1, 10):
    for cells in combinations(range(9), size):
        near = {c: [d for d in neighbours3(c) if d in cells] for c in cells}
        seen, todo = {cells[0]}, [cells[0]]
        while todo:
            for d in near[todo.pop()]:
                if d not in seen:
                    seen.add(d)
                    todo.append(d)
        if len(seen) == size and sum(map(len, near.values())) == 2 * size - 2 and max(map(len, near.values())) <= 2:
            paths.append(frozenset(cells))
paths = [p for p in paths if not any(p < q for q in paths)]
for A, B, C in product(paths, repeat=3):
    cells = {(x, y, z) for x, y, z in product(range(3), repeat=3)
             if 3 * x + y in A and 3 * y + z in B and 3 * x + z in C}
    while True:
        ends = {c for c in cells if sum(
            tuple(c[k] + (d if k == i else 0) for k in range(3)) in cells for i in range(3) for d in (1, -1)) <= 1}
        if not ends:
            break
        cells -= ends
    assert not cells
print(f"three path mazes of side 3: {len(paths)} longest mazes, {len(paths) ** 3} triples, no ring of legal cells")
print("all checks passed")
