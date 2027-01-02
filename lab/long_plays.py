"""Machines of straight bars that object only in pairs and have long shortest plays.

A machine is a list of numbers of places and a dictionary of forbidden pairs:
forbidden[i, j] with i < j is a set of pairs (place of bar i, place of bar j).
A step moves one bar by one place. All functions work from this list alone.
"""
from collections import deque


def machine(places, rule):
    """Collect the forbidden pairs of rule(i, a, j, b) -> True if the two places may meet."""
    forbidden = {}
    for i in range(len(places)):
        for j in range(i + 1, len(places)):
            bad = {(a, b) for a in range(places[i]) for b in range(places[j])
                   if not (rule(i, a, j, b) and rule(j, b, i, a))}
            if bad:
                forbidden[i, j] = bad
    return list(places), forbidden


def rings(n):
    """Bar i halfway needs the bar before it in and all earlier bars out."""
    def rule(i, a, j, b):
        if a != 1 or j > i:
            return True
        return b == 2 if j == i - 1 else b == 0
    return machine([3] * n, rule)


def chain(n):
    """Five places. A bar at 0 or 4 needs the bar before it at 0, a bar at 2 needs it at 4."""
    def rule(i, a, j, b):
        if j != i - 1 or a in (1, 3):
            return True
        return b == (4 if a == 2 else 0)
    return machine([5] * n, rule)


def witnesses(n):
    """The rings with n - 2 two-place witnesses, for n at least 2. No bar touches more than four.
    Witness t (bar n + t) may be up only if ring bar t is out and witness t - 1 is up.
    Ring bar i halfway needs bar i - 1 in and witness i - 2 up."""
    def rule(i, a, j, b):
        if i < n and j < n:
            return not (a == 1 and j == i - 1) or b == 2
        if i < n:
            return not (a == 1 and j - n == i - 2) or b == 1
        if j < n:
            return not (a == 1 and j == i - n) or b == 0
        return not (a == 1 and j == i - 1) or b == 1
    return machine([3] * n + [2] * (n - 2), rule)


def comb(n):
    """Rings on n - 1 bars and one more bar that may leave place 0 only while no ring is halfway."""
    places, forbidden = rings(n - 1)
    forbidden = dict(forbidden)
    for i in range(n - 1):
        forbidden[i, n - 1] = {(1, 1), (1, 2)}
    return places + [3], forbidden


def branches(n, doors):
    """Rings on n bars and one more bar for each pose in doors. An extra bar may be halfway only
    at its door, and two extra bars are never off place 0 together."""
    places, forbidden = rings(n)
    forbidden = dict(forbidden)
    for t, door in enumerate(doors):
        for i in range(n):
            forbidden[i, n + t] = {(a, 1) for a in range(3) if a != door[i]}
        for s in range(t):
            forbidden[n + s, n + t] = {(a, b) for a in (1, 2) for b in (1, 2)}
    return places + [3] * len(doors), forbidden


def neighbours(places, forbidden, pose):
    for i in range(len(places)):
        for e in (-1, 1):
            a = pose[i] + e
            if 0 <= a < places[i] and all(
                    (a, pose[j]) not in forbidden.get((i, j), ()) if i < j else
                    (pose[j], a) not in forbidden.get((j, i), ())
                    for j in range(len(places)) if j != i):
                yield pose[:i] + (a,) + pose[i + 1:]


def legal(forbidden, pose):
    return all((pose[i], pose[j]) not in bad for (i, j), bad in forbidden.items())


def flood(places, forbidden, start):
    """Distances from start through legal poses."""
    found = {start: 0}
    queue = deque([start])
    while queue:
        pose = queue.popleft()
        for other in neighbours(places, forbidden, pose):
            if other not in found:
                found[other] = found[pose] + 1
                queue.append(other)
    return found


def contacts(places, forbidden):
    """How many other bars each bar touches."""
    return [sum(i in pair for pair in forbidden) for i in range(len(places))]


def longest(n, k=3):
    """The largest distance over all machines with n bars of k places, by complete search.

    A shortest play stays shortest when every pair it does not use is forbidden. So it is enough
    to grow plays that are shortest in the machine whose allowed pairs are those they use."""
    size = k ** n
    step = [k ** i for i in range(n)]
    digit = [[x // s % k for s in step] for x in range(size)]
    up = [sum(1 << x for x in range(size) if digit[x][i] < k - 1) for i in range(n)]
    down = [sum(1 << x for x in range(size) if digit[x][i] > 0) for i in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    full = (1 << size) - 1
    cell = [{(a, b): sum(1 << x for x in range(size) if digit[x][i] == a and digit[x][j] == b)
             for a in range(k) for b in range(k)} for i, j in pairs]
    best = [0, None]

    def distance(room, start, goal, limit):
        seen = front = 1 << start
        for d in range(1, limit + 1):
            new = 0
            for i in range(n):
                new |= (front & up[i]) << step[i] | (front & down[i]) >> step[i]
            front = new & room & ~seen
            if front >> goal & 1:
                return d
            if not front:
                break
            seen |= front
        return None

    def grow(path, used):
        if len(path) - 1 > best[0]:
            best[:] = [len(path) - 1, list(path)]
        here = path[-1]
        for i in range(n):
            for e in (-1, 1):
                if not 0 <= digit[here][i] + e < k:
                    continue
                there = here + e * step[i]
                new = [u | cell[p][digit[there][a], digit[there][b]]
                       for p, ((a, b), u) in enumerate(zip(pairs, used))]
                room = full
                for u in new:
                    room &= u
                if distance(room, path[0], there, len(path)) == len(path):
                    path.append(there)
                    grow(path, new)
                    path.pop()

    for x in range(size):
        # turning bars around and renaming them leaves these starts
        if all(2 * a <= k - 1 for a in digit[x]) and digit[x] == sorted(digit[x]):
            grow([x], [cell[p][digit[x][a], digit[x][b]] for p, (a, b) in enumerate(pairs)])
    return best[0], [tuple(digit[x]) for x in best[1]]


def paper(n=3):
    """The forbidden pairs of the rings as lines for a paper puzzle."""
    word = ("out", "halfway", "in")
    places, forbidden = rings(n)
    for (i, j), bad in sorted(forbidden.items()):
        for a, b in sorted(bad):
            yield f"bar {i + 1} {word[a]} with bar {j + 1} {word[b]}"


if __name__ == "__main__":
    for line in paper(3):
        print(line)
    for n in range(1, 7):
        m = rings(n)
        found = flood(*m, (0,) * n)
        print(n, len(found), found[(0,) * (n - 1) + (2,)], 2 * (2 ** n - 1))
