"""Which puzzles does a hand of limited work or force play on a springy landscape?

Checks the classes of research/motion/limited_push.md on all small puzzles.
A puzzle on n positions is a tuple of bit masks. Bit q of entry p says that p to q is one move.
Landscapes are run through by brute force with small whole numbers.

Run `python3 -B lab/limited_push.py`.
"""
from itertools import combinations, permutations, product


def puzzles(n):
    pairs = [(p, q) for p in range(n) for q in range(n) if p != q]
    for bits in range(1 << len(pairs)):
        rows = [0] * n
        for i, (p, q) in enumerate(pairs):
            if bits >> i & 1:
                rows[p] |= 1 << q
        yield tuple(rows)


def nested(Z):
    """Any two of the sets {p and everything one move from p} are nested or disjoint."""
    N = [Z[p] | 1 << p for p in range(len(Z))]
    return all(not a & b or a & b in (a, b) for a, b in combinations(N, 2))


def one_way(Z):
    n = len(Z)
    return [sum(1 << q for q in range(n) if Z[p] >> q & 1 and not Z[q] >> p & 1) for p in range(n)]


def no_circle(rows, alive):
    """No closed walk inside `alive`."""
    while alive:
        ends = [p for p in range(len(rows)) if alive >> p & 1 and not rows[p] & alive]
        if not ends:
            return False
        for p in ends:
            alive &= ~(1 << p)
    return True


def transitive(Z):
    n = len(Z)
    return all(not (Z[p] >> q & 1) or not Z[q] & ~(Z[p] | 1 << p) for p in range(n) for q in range(n))


def breakers(Z):
    """Least number of positions that meet every circle of one-way moves."""
    n, rows = len(Z), one_way(Z)
    return min(bin(S).count("1") for S in range(1 << n) if no_circle(rows, (1 << n) - 1 & ~S))


def read(n, test):
    return tuple(sum(1 << q for q in range(n) if q != p and test(p, q)) for p in range(n))


def carried(n):
    """Every play of one landscape when the hand carries the part over other wells. Any lowest
    passes that fit together. F is taken off the passes, so they may be as small as 0."""
    pairs = list(combinations(range(n), 2))
    found, passes = set(), set()
    for w in product(range(n + 1), repeat=len(pairs)):
        B = [[0] * n for _ in range(n)]
        for (p, q), h in zip(pairs, w):
            B[p][q] = B[q][p] = h
        for m in range(n):
            for p in range(n):
                for q in range(n):
                    B[p][q] = min(B[p][q], max(B[p][m], B[m][q])) if p != q else 0
        passes.add(tuple(map(tuple, B)))
    for B in passes:
        for E in product(range(n), repeat=n):
            found.add(read(n, lambda p, q: B[p][q] <= E[p]))
    return found


def on_track(n):
    """The same for one slider on a line with n wells and n - 1 humps."""
    found = set()
    for order in permutations(range(n)):
        at = {p: i for i, p in enumerate(order)}
        for humps in product(range(n + 1), repeat=n - 1):
            for E in product(range(n), repeat=n):
                found.add(read(n, lambda p, q:
                               max(humps[min(at[p], at[q]):max(at[p], at[q])]) <= E[p]))
    return found


def snapped(n):
    """Every push ends in the next well. Each pair has its own lowest pass."""
    pairs = list(combinations(range(n), 2))
    found = set()
    for E in product(range(n), repeat=n):
        options = []
        for p, q in pairs:
            options.append({(h <= E[p], h <= E[q]) for h in range(n + 1)})
        for pick in product(*options):
            rows = [0] * n
            for (p, q), (there, back) in zip(pairs, pick):
                if there:
                    rows[p] |= 1 << q
                if back:
                    rows[q] |= 1 << p
            found.add(tuple(rows))
    return found


def is_puzzle(G, look, n):
    """The puzzle that the wells G show, or None if two wells of one look offer different moves."""
    rows = [None] * n
    for s in range(len(G)):
        seen, todo, out = {s}, [s], 0
        while todo:
            a = todo.pop()
            for b in range(len(G)):
                if G[a] >> b & 1:
                    if look[b] != look[a]:
                        out |= 1 << look[b]
                    elif b not in seen:
                        seen.add(b)
                        todo.append(b)
        if rows[look[s]] not in (None, out):
            return None
        rows[look[s]] = out
    return tuple(rows)


def shown(graphs, w, n):
    found = set()
    looks = [f for f in product(range(n), repeat=w) if set(f) == set(range(n)) and list(f) == sorted(f)]
    for G in graphs:
        for look in looks:
            Z = is_puzzle(G, look, n)
            if Z is not None:
                found.add(Z)
    return found


if __name__ == "__main__":
    for n in (2, 3, 4):
        everything = list(puzzles(n))
        A = {Z for Z in everything if nested(Z)}
        B = {Z for Z in everything if no_circle(one_way(Z), (1 << n) - 1)}
        assert carried(n) == A == on_track(n)
        assert snapped(n) == B
        C = {Z for Z in everything if transitive(Z)}
        print(n, "positions:", len(everything), "puzzles, nested", len(A), "no one-way circle", len(B),
              "transitive", len(C))
    need = {}
    for w in (3, 4):
        graphs = snapped(w)
        for Z in shown(graphs, w, 3):
            need.setdefault(Z, w)
    for Z in puzzles(3):
        assert need.get(Z) == 3 + breakers(Z), Z
    print("3 positions: least number of wells is 3 plus the least number of positions that meet "
          "every one-way circle, for all 64 puzzles")
