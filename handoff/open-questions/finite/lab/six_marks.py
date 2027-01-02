"""Six marks on a wheel that is read with one contact and put back.

Companion of research/travel/six_marks.md. A layout is a tuple of six gaps. A setting is a
starting site and a direction. All costs count clicks and include the return.
"""
from functools import lru_cache
from itertools import combinations, permutations


def layouts(n, k=6):
    """Layouts of k marks with no symmetry, one for each class under rotation and reversal."""
    for cuts in combinations(range(1, n), k - 1):
        g = tuple(y - x for x, y in zip((0,) + cuts, cuts + (n,)))
        if g[0] != min(g):
            continue
        forms = [s[i:] + s[:i] for s in (g, g[::-1]) for i in range(k)]
        if g == min(forms) and forms.count(g) == 1:
            yield g


def readings(g):
    """The full circle of bits seen from every setting, as a dictionary."""
    n, marks, x = sum(g), set(), 0
    for d in g:
        marks.add(x)
        x += d
    return {(x, s): tuple(int((x + s*t) % n in marks) for t in range(n))
            for x in range(n) for s in (1, -1)}


def optimum(g):
    """Exact adaptive cost of one layout, by minimax over single clicks on sets of settings.

    The state is the set of settings still possible, the interval already seen and the
    present displacement. The search looks for a route below one lap by raising the budget.
    """
    n, rows = sum(g), readings(g)

    @lru_cache(None)
    def win(alive, left, right, at, budget):
        if len(alive) <= 1:
            return abs(at) <= budget
        if abs(at) >= budget:
            return False
        for step in (1, -1):
            to = at + step
            if -left <= to <= right:
                # a known site gives no bit; go on only if the move continues to a new one
                continue
            l, r = max(left, -to), max(right, to)
            sides = ({}, {})
            for s in alive:
                sides[rows[s][to % n]][s] = 1
            if all(win(frozenset(p), l, r, to, budget-1) for p in sides if p):
                return True
        # cross the known interval to its other end
        for to in (-left, right):
            if to != at and win(alive, left, right, to, budget - abs(to-at)):
                return True
        return False

    def start(budget):
        groups = [frozenset(s for s in rows if rows[s][0] == b) for b in (0, 1)]
        return all(win(p, 0, 0, 0, budget) for p in groups if p)

    return next((b for b in range(n) if start(b)), n)


def formula(n):
    """The adaptive minimum for six marks. Below nine sites every layout has a symmetry."""
    return {9: 9, 10: 10, 11: 10}[n] if n < 12 else 2*((n+3)//4) + 2


SMALL = {12: (1, 1, 2, 1, 3, 4), 13: (1, 1, 2, 1, 3, 5), 14: (1, 1, 2, 1, 4, 5),
         15: (1, 1, 3, 1, 4, 5)}


def best(n):
    """A layout that attains the formula, for n at least twelve."""
    if n in SMALL:
        return SMALL[n]
    h = (n+3)//4 + 1
    short = 4*h - 4 - n
    a, b, c, d = h-3, h-2, h-1, h
    while short:
        if a > 2:
            a, short = a-1, short-1
        elif b > a+1:
            b, short = b-1, short-1
        else:
            c, short = c-1, short-1
    return 1, a, b, 1, c, d


def sweep(g, h, see):
    """Identify the setting inside span h. `see(j)` is the bit at displacement j.

    Returns the two extents, right and left of the first mark, and the distance to it.
    """
    t = 0
    while not see(t):
        t += 1
    if see(t+1) or t:
        return t, 1, h-1
    return t, h-1, 1


def replay(g, h):
    """Play the sweep from every setting and return the set of costs."""
    n, rows, seen, costs = sum(g), readings(g), {}, set()
    for s, row in rows.items():
        asked = []

        def see(j):
            asked.append(j)
            return row[j % n]

        t, right, left = sweep(g, h, see)
        assert left >= t, "the left sweep passes the starting site"
        assert max(asked) <= t + right
        route = [0]
        for to in (t+right, t-left, 0):
            while route[-1] != to:
                route.append(route[-1] + (1 if to > route[-1] else -1))
        bits = tuple((p, row[p % n]) for p in route)
        assert bits not in seen, (g, s, seen[bits])
        seen[bits] = s
        costs.add(len(route)-1)
    return costs


def six_best(h):
    """The six layouts on 4h-4 sites: units between two pairs from h-3, h-2, h-1, h."""
    out = set()
    for p in permutations(range(h-3, h+1)):
        g = (1, p[0], p[1], 1, p[2], p[3])
        out.add(min(s[i:] + s[:i] for s in (g, g[::-1]) for i in range(6)))
    return out


if __name__ == "__main__":
    print("sites, least clicks, clicks above half the sites, a best layout")
    for n in range(12, 41):
        print(n, formula(n), formula(n) - n/2, best(n))
