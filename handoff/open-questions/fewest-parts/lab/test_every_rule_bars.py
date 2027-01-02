"""List every legal pose of the machines of every_rule_bars.py and test exactness.

Plain python3.  The contacts are first expanded to tables.  The test of exactness reads only
the tables, the cut and the rule.
"""
import random
import sys
from every_rule_bars import Kit, play


def tables(kit):
    n, N = kit.n, kit.size
    t = {}
    for j in range(n):
        for k in range(n):
            if j == k:
                continue
            rows = [0] * N
            t[j, k] = rows
    # A place of a forbidden setting has no legal pair with another such place.
    live = [[kit.label(j, p)[0] in kit.allowed for p in range(N)] for j in range(n)]
    for j in range(n):
        for k in range(j):
            a, b = t[j, k], t[k, j]
            good = [q for q in range(N) if live[k][q]]
            for p in range(N):
                for q in range(N) if live[j][p] else good:
                    if kit.ok(j, p, k, q):
                        a[p] |= 1 << q
                        b[q] |= 1 << p
    return t


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length() - 1
        x ^= y


def check(n, N, cut, allowed, t):
    """Conditions (1), (2), (3) from the tables alone.  Returns (reason or None, poses)."""
    allowed = set(allowed)
    poses = []

    def grow(p, left):
        d = len(p)
        if d == n:
            poses.append(p)
            return
        for a in bits(left[0]):
            rest = [left[e - d] & t[d, e][a] for e in range(d + 1, n)]
            if all(rest):
                grow(p + (a,), rest)
    grow((), [(1 << N) - 1] * n)
    number = {p: x for x, p in enumerate(poses)}
    up = list(range(len(poses)))

    def root(x):
        while up[x] != x:
            up[x] = up[up[x]]
            x = up[x]
        return x
    read = [sum(1 << j for j in range(n) if p[j] >= cut) for p in poses]
    if not set(read) <= allowed:
        return "forbidden setting", len(poses)
    if set(read) != allowed:
        return "missing setting", len(poses)
    pieces, changes = len(poses), set()
    for p, x in number.items():
        for j in range(n):
            y = number.get(p[:j] + (p[j] + 1,) + p[j + 1:])
            if y is None:
                continue
            if read[x] == read[y]:
                a, b = root(x), root(y)
                if a != b:
                    up[a] = b
                    pieces -= 1
            else:
                changes.add((read[x], read[y]))
    if pieces != len(allowed):
        return "not connected", len(poses)
    for s in allowed:
        for i in range(n):
            u = s | 1 << i
            if u != s and u in allowed and (s, u) not in changes:
                return "missing change", len(poses)
    return None, len(poses)


def main():
    rng = random.Random(5)
    for n in range(4, 7):
        for _ in range(6):
            rule = [s for s in range(1 << n) if rng.random() < .7]
            kit = Kit(n, rule)
            for s in rule[:4]:
                for i in range(n):
                    if s ^ 1 << i in kit.allowed:
                        for p in play(kit, s, i):
                            assert all(kit.ok(j, p[j], k, p[k])
                                       for j in range(n) for k in range(j))
    print("all poses of sample plays are legal for 4, 5 and 6 switches")
    rules = [[], [0], [0, 15], [1, 2, 4, 8], [0, 1, 3, 2], [0, 1, 3, 7, 6], [5, 7, 13, 15, 10]]
    for rule in rules:
        kit = Kit(4, rule)
        reason, count = check(4, kit.size, kit.cut, rule, tables(kit))
        print("4 bars, settings", rule, "poses", count, "exact" if reason is None else reason)
        assert reason is None
    kit = Kit(3, range(8))
    reason, count = check(3, kit.size, kit.cut, range(8), tables(kit))
    print("3 bars with the same contacts and all 8 settings:", reason)
    assert reason is not None


if __name__ == "__main__":
    main()
