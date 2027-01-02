"""Cells, turns and charges of a shortest play, for bars that object only in pairs.

A play is a list of poses. A pose is a tuple of places 0, ..., k-1. The machine of a play allows
exactly the pairs of places that the play uses. See research/longest_plays.md.
"""
from collections import Counter, deque


def cells(play):
    """For every time the gap that each bar crossed last, or will cross first. Gap v is {v, v+1}."""
    n, out = len(play[0]), [[None] * len(play[0]) for _ in play]
    for i in range(n):
        gap = [min(a[i], b[i]) if a[i] != b[i] else None for a, b in zip(play, play[1:])]
        now = next((g for g in gap if g is not None), max(play[0][i] - 1, 0))
        for t in range(len(play)):
            if t and gap[t - 1] is not None:
                now = gap[t - 1]
            out[t][i] = now
    return [tuple(c) for c in out]


def charges(play, k):
    """The cells charged by turns at inner places, one entry per charge."""
    c, last, out = cells(play), len(play) - 1, []
    for i in range(len(play[0])):
        a = 0
        while a <= last:
            b = a
            while b < last and play[b + 1][i] == play[a][i]:
                b += 1
            v, g = play[a][i], c[a][i]
            through = b < last and min(v, play[b + 1][i]) != g
            if 0 < v < k - 1 and not through and (a, b) != (0, last):
                for s in [a] * (a > 0) + [b] * (b < last):
                    out.append(c[s][:i] + (2 * v - 1 - g,) + c[s][i + 1:])
            a = b + 1
    return out


def used(play):
    """The pairs of places that occur in the play."""
    n = len(play[0])
    return {(i, j, p[i], p[j]) for p in play for i in range(n) for j in range(i)}


def distance(pairs, k, start, goal, limit):
    """Distance in the machine whose allowed pairs are given, or None above the limit."""
    n, found, queue = len(start), {start: 0}, deque([start])
    while queue:
        p = queue.popleft()
        if p == goal:
            return found[p]
        if found[p] == limit:
            continue
        for i in range(n):
            for a in (p[i] - 1, p[i] + 1):
                q = p[:i] + (a,) + p[i + 1:]
                if 0 <= a < k and q not in found and all(
                        (max(i, j), min(i, j), q[max(i, j)], q[min(i, j)]) in pairs
                        for j in range(n) if j != i):
                    found[q] = found[p] + 1
                    queue.append(q)
    return None


def plays(n, k):
    """All plays that are shortest in their own machine, up to turning and renaming bars."""
    def grow(play):
        yield play
        p = play[-1]
        for i in range(n):
            for a in (p[i] - 1, p[i] + 1):
                if 0 <= a < k:
                    new = play + [p[:i] + (a,) + p[i + 1:]]
                    if distance(used(new), k, new[0], new[-1], len(play)) == len(play):
                        yield from grow(new)

    def starts(m, low):
        if m == 0:
            yield ()
        else:
            for a in range(low, (k + 1) // 2):
                for rest in starts(m - 1, a):
                    yield (a,) + rest
    for s in starts(n, 0):
        yield from grow([s])


def account(play, k):
    """Length, visited cells, missed cells, number of charges and the most charges on one cell."""
    seen, paid = set(cells(play)), Counter(charges(play, k))
    assert not seen & set(paid)
    return (len(play) - 1, len(seen), (k - 1) ** len(play[0]) - len(seen),
            sum(paid.values()), max(paid.values(), default=0))


if __name__ == "__main__":
    for n, k in ((1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (2, 5)):
        table = [account(p, k) for p in plays(n, k)]
        print(f"{n} bars, {k} places: {len(table)} plays, longest {max(t[0] for t in table)}, "
              f"bound {2 * (k - 1) ** n - 2}, most charges on a cell {max(t[4] for t in table)}")
