"""Plays in which several parts move at once. See research/bars/many_hands.md.

A machine is a list of numbers of places and a set of blocked pairs (i, x, j, y): bar i at x and
bar j at y may not occur together. A step is (bar, lower place of the gap, direction).
A round is a list of steps of different bars, every two of which can be made in either order.
"""

from collections import deque
from itertools import combinations, product


class Bars:
    def __init__(self, places, blocked):
        self.places = tuple(places)
        self.blocked = set()
        for i, x, j, y in blocked:
            self.blocked |= {(i, x, j, y), (j, y, i, x)}

    def legal(self, p):
        return (all(0 <= x < n for x, n in zip(p, self.places)) and
                not any((i, p[i], j, p[j]) in self.blocked
                        for i, j in combinations(range(len(p)), 2)))

    def free(self, a, b):
        """Two steps do not disturb each other. This is read off the letters alone."""
        return a[0] != b[0] and not any((a[0], a[1] + x, b[0], b[1] + y) in self.blocked
                                        for x in (0, 1) for y in (0, 1))

    def rounds_from(self, p, hands):
        """All rounds from p, as (number of steps, next pose). Every pose in between is tested."""
        found = []
        for d in product((-1, 0, 1), repeat=len(p)):
            moved = [i for i, x in enumerate(d) if x]
            if moved and len(moved) <= hands and all(
                    self.legal(tuple(x + (d[i] if i in part else 0) for i, x in enumerate(p)))
                    for k in range(1, len(moved) + 1) for part in combinations(moved, k)):
                found.append((len(moved), tuple(map(sum, zip(p, d)))))
        return found

    def compare(self, s, t, hands):
        """Fewest steps, fewest rounds among the plays with the fewest steps, fewest rounds.
        None if t cannot be reached."""
        fast, slow, best = {s: 0}, {s: 0}, {s: 0}
        moves, queue = {}, deque([s])
        while queue:
            p = queue.popleft()
            moves[p] = self.rounds_from(p, hands)
            for _, q in moves[p]:
                if q not in fast:
                    fast[q] = fast[p] + 1
                    queue.append(q)
        if t not in fast:
            return None
        order, queue = [], deque([s])
        while queue:
            p = queue.popleft()
            order.append(p)
            for k, q in moves[p]:
                if k == 1 and q not in slow:
                    slow[q] = slow[p] + 1
                    queue.append(q)
        for p in order:
            for k, q in moves[p]:
                if slow[q] == slow[p] + k:
                    best[q] = min(best.get(q, best[p] + 1), best[p] + 1)
        return slow[t], best[t], fast[t]


def unwind(free, word):
    """Exchange and cancel until nothing cancels. The result is shortest of its kind."""
    row = []
    for a in reversed(word):
        back = (a[0], a[1], -a[2])
        for k, b in enumerate(row):
            if b == back:
                del row[k]
                break
            if not free(a, b):
                row.insert(0, a)
                break
        else:
            row.insert(0, a)
    return row


def greedy(free, word):
    """Put every step into the earliest round that it can reach."""
    rounds = []
    for a in word:
        k = len(rounds)
        while k and all(free(a, b) for b in rounds[k - 1]):
            k -= 1
        if k == len(rounds):
            rounds.append([])
        rounds[k].append(a)
    return rounds


def longest_chain(free, word):
    """The greatest number of steps of a word of which each disturbs the next."""
    best = []
    for k, a in enumerate(word):
        best.append(1 + max((best[l] for l in range(k) if not free(word[l], a)), default=0))
    return max(best, default=0)


def cut(rounds, hands):
    return [r[k:k + hands] for r in rounds for k in range(0, len(r), hands)]


def least_rounds(before, hands):
    """Fewest rounds for unit steps where step k waits for the steps in before[k]."""
    n = len(before)
    layer, count = {frozenset()}, 0
    while not any(len(d) == n for d in layer):
        later = set()
        for d in layer:
            ready = [k for k in range(n) if k not in d and before[k] <= d]
            if not ready:
                return None
            for c in combinations(ready, min(hands, len(ready))):
                later.add(d | set(c))
        layer, count = later, count + 1
    return count


def first_rounds(before, hands):
    """The first rounds of all quickest schedules."""
    n, best = len(before), least_rounds(before, hands)
    found = []
    ready = [k for k in range(n) if not before[k]]
    for c in combinations(ready, min(hands, len(ready))):
        rest = [k for k in range(n) if k not in c]
        sub = [{rest.index(x) for x in before[k] if x not in c} for k in rest]
        if least_rounds(sub, hands) == best - 1:
            found.append(set(c))
    return found


def one_order(before, goals):
    """An order of the steps which, cut from the left into rounds of at most h steps, needs at
    most goals[h] rounds for every h. None if there is no such order."""
    n = len(before)

    def go(done, order, state):
        if len(order) == n:
            return order
        for k in range(n):
            if k in done or not before[k] <= done:
                continue
            new = {}
            for h, (count, block) in state.items():
                if count == 0 or len(block) == h or before[k] & block:
                    count, block = count + 1, frozenset()
                block = block | {k}
                left = n - len(order) - 1 - (h - len(block))
                if count + max(0, -(-left // h)) > goals[h]:
                    break
                new[h] = count, block
            else:
                found = go(done | {k}, order + [k], new)
                if found:
                    return found
        return None

    return go(frozenset(), [], {h: (0, frozenset()) for h in goals})


def corner_order(contacts, s, t):
    """The steps from s to t for contacts that block corners, and what each step waits for.

    A contact (i, side, a, j, side, b) blocks bar i at or beyond a together with bar j at or
    beyond b. Side +1 means at or above, -1 at or below. Each contact gives at most one wait."""
    steps, name = [], {}
    for i, (x, y) in enumerate(zip(s, t)):
        d = 1 if y > x else -1
        for k, z in enumerate(range(x, y, d)):
            name[i, z] = len(steps)           # the step of bar i that leaves z
            steps.append((i, min(z, z + d), d))
    before = [set() for _ in steps]
    for (i, z), k in name.items():
        d = steps[k][2]
        if (i, z - d) in name:
            before[k].add(name[i, z - d])

    def inside(side, a, x):
        return side * x >= side * a

    for c in contacts:
        for (i, u, a), (j, v, b) in ((c[:3], c[3:]), (c[3:], c[:3])):
            # bar i enters its side on the way, bar j leaves its side: j has to leave first
            if (not inside(u, a, s[i]) and inside(u, a, t[i]) and
                    inside(v, b, s[j]) and not inside(v, b, t[j])):
                before[name[i, a - u]].add(name[j, b])
    return steps, before


def closure(before):
    full = [set(b) for b in before]
    for _ in before:
        for b in full:
            for k in list(b):
                b |= full[k]
    return full


def height(before):
    """Longest chain. None if the waits run in a circle."""
    return least_rounds(before, max(1, len(before)))


def together(legal, p, t):
    """Every helpful step that is legal now, all at once."""
    def near(x, g):
        return x + (g > x) - (g < x)
    return tuple(near(x, g) if legal(p[:i] + (near(x, g),) + p[i + 1:]) else x
                 for i, (x, g) in enumerate(zip(p, t)))


# The smallest machine in which the shortest solution is not the quickest for two hands.
DETOUR = Bars((3, 6), [(0, 0, 1, 5), (0, 1, 1, 3)])
DETOUR_START, DETOUR_GOAL = (0, 0), (1, 5)


def crowd(h, k):
    """h bars with the places -1..k+1, shifted up by one. Shortest solutions move one bar at a time
    for h*k rounds. Detours of 4(h-1) further steps need at most k + 6h - 5 rounds."""
    def allowed(x, y):
        return y == -1 or x == k + 1 or x - y in (0, 1) or x - y >= 3
    span = range(-1, k + 2)
    blocked = [(i, x + 1, j, y + 1) for i, j in combinations(range(h), 2)
               for x in span for y in span if not allowed(x, y)]
    return Bars((k + 3,) * h, blocked), (1,) * h, (k + 1,) * h


# Steps a b c d e, then P, then Q Q Q, then R R R. No list of priorities serves three and four hands.
THREE_FOUR = [set()] * 5 + [{0, 1, 2}] + [{0, 1, 3, 4}] * 3 + [{0, 1, 2, 3, 4}] * 3
# Steps a b c d, then u v, then m m m, then w, then t t. No order serves two and three hands.
TWO_THREE = ([set()] * 4 + [{0, 1}] * 2 + [{0, 1, 2, 3}] * 3 + [{0, 1, 2, 3, 4, 6, 7, 8}] +
             [set(range(9))] * 2)


if __name__ == "__main__":
    print("3 and 6 places, steps / rounds of a shortest play / fewest rounds, two hands:",
          DETOUR.compare(DETOUR_START, DETOUR_GOAL, 2))
    for h, k in ((2, 8), (2, 20), (3, 8)):
        m, s, t = crowd(h, k)
        print(f"{h} bars, distance {k}:", m.compare(s, t, h))
    for name, w in (("three and four", THREE_FOUR), ("two and three", TWO_THREE)):
        print(name, {h: least_rounds(w, h) for h in (2, 3, 4)})
