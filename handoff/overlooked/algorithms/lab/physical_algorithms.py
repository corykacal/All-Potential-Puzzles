"""Small machines that do a job when they are pushed by hand, checked by search.

  python -B lab/physical_algorithms.py            build every family and check it
  python -B lab/physical_algorithms.py --count    parts against the general recipe
  python -B lab/physical_algorithms.py --search   the searches for small machines

A machine is a list of parts and a contact list. A place is a tuple. A straight bar has places
(0,), (1,), ... and a plate has places (out, side). One move changes one number of one part by one.
A contact names two parts and the pairs of their places that exclude each other. There are no other
rules. See research/background/physical_algorithms.md.
"""

import argparse
from collections import deque
from itertools import combinations, product


class Machine:
    """`places[i]` lists the places of part i. `touch[i, j]` with i < j is the set of excluded
    pairs. `shown` lists the numbers the player reads, as pairs (part, which number)."""

    def __init__(self, places, touch, shown):
        self.places = [list(p) for p in places]
        self.shown = list(shown)
        self.touch = {}
        for (i, j), bad in touch.items():
            bad = {(x, y) for x in self.places[i] for y in self.places[j] if (x, y) in bad}
            if i > j:
                i, j, bad = j, i, {(y, x) for x, y in bad}
            if bad:
                self.touch.setdefault((i, j), set()).update(bad)
        sets = [set(p) for p in self.places]
        self.steps = [{x: [y for k in range(len(x)) for d in (-1, 1)
                           if (y := x[:k] + (x[k] + d,) + x[k + 1:]) in s] for x in s} for s in sets]
        self.near = [[] for _ in self.places]
        for (i, j), bad in self.touch.items():
            self.near[i].append((j, {(x, y) for x, y in bad}))
            self.near[j].append((i, {(y, x) for x, y in bad}))

    def fits(self, pose, i, x):
        return all((x, pose[j]) not in bad for j, bad in self.near[i])

    def legal(self):
        """All legal poses."""
        poses = [()]
        for i, mine in enumerate(self.places):
            back = [(a, bad) for (a, b), bad in self.touch.items() if b == i]
            poses = [p + (x,) for p in poses for x in mine
                     if all((p[a], x) not in bad for a, bad in back)]
        return poses

    def moves(self, pose):
        for i, x in enumerate(pose):
            for y in self.steps[i][x]:
                if self.fits(pose, i, y):
                    yield pose[:i] + (y,) + pose[i + 1:]

    def read(self, pose):
        return tuple(pose[i][k] for i, k in self.shown)

    def distance(self, start, goal):
        """Fewest moves, silent ones included. `goal` is a test."""
        seen, queue = {start: 0}, deque([start])
        while queue:
            p = queue.popleft()
            if goal(p):
                return seen[p]
            for q in self.moves(p):
                if q not in seen:
                    seen[q] = seen[p] + 1
                    queue.append(q)
        return None


def faults(machine, rule):
    """The machine is exactly `rule` on its readings if this list is empty."""
    poses = machine.legal()
    groups, found = {}, []
    for p in poses:
        groups.setdefault(machine.read(p), []).append(p)
    values = [sorted({x[k] for x in machine.places[i]}) for i, k in machine.shown]
    allowed = {s for s in product(*values) if rule(s)}
    found += [("shows a forbidden setting", s) for s in groups if s not in allowed]
    found += [("cannot show", s) for s in allowed if s not in groups]
    for s, group in groups.items():
        seen, stack = {group[0]}, [group[0]]
        while stack:
            for q in machine.moves(stack.pop()):
                if q not in seen and machine.read(q) == s:
                    seen.add(q)
                    stack.append(q)
        if len(seen) < len(group):
            found.append(("falls apart", s))
    made = {(machine.read(p), machine.read(q)) for p in poses for q in machine.moves(p)}
    for s in allowed:
        for k in range(len(s)):
            t = s[:k] + (s[k] + 1,) + s[k + 1:]
            if t in allowed and (s, t) not in made:
                found.append(("misses the change", (s, t)))
    return found


# The families

def slack_line(weights, slack):
    """Plates of which only neighbours touch. The plates that are out weigh at most `slack`."""
    n = len(weights)
    places = [[(b, y) for b in (0, 1) for y in range(slack + 1) if y >= b * w] for w in weights]
    touch = {(i, i + 1): {(x, z) for x in places[i] for z in places[i + 1]
                          if x[1] + z[0] * weights[i + 1] > z[1]} for i in range(n - 1)}
    return Machine(places, touch, [(i, 0) for i in range(n)])


def quorum(n, k):
    """n keys and a bolt. The bolt is out only while at least k keys are in."""
    return slack_line([1] * n + [k], n)


def one_at_a_time(n):
    """Straight bars with three places, of which only neighbours touch. Place 2 is out."""
    bar = [(0,), (1,), (2,)]
    bad = {(x, y) for x in bar for y in bar if x != (0,) and y != (1,)}
    return Machine([bar] * n, {(i, i + 1): bad for i in range(n - 1)}, [(i, 0) for i in range(n)])


def order_lock(word, n=None):
    """Sliders that can only move in the order of `word`. Slider i has one place per step more."""
    n = n or max(word) + 1
    count, times = [0] * n, []
    for i in word:
        times.append((i, count[i]))
        count[i] += 1
    touch = {}
    for (i, a), (j, b) in zip(times, times[1:]):
        if i != j:
            bad = {((x,), (y,)) for x in range(count[i] + 1) for y in range(count[j] + 1)
                   if y > b and x <= a}
            key = (i, j) if i < j else (j, i)
            touch.setdefault(key, set()).update(bad if i < j else {(y, x) for x, y in bad})
    return Machine([[(x,) for x in range(c + 1)] for c in count], touch, [(i, 0) for i in range(n)])


def precedence_lock(chains, before):
    """Steps with a partial order. `chains[i]` lists the steps of slider i. `before` lists pairs of
    steps and contains all pairs of the order that are not consequences of others."""
    where = {s: (i, a) for i, c in enumerate(chains) for a, s in enumerate(c)}
    touch = {}
    for s, t in before:
        (i, a), (j, b) = where[s], where[t]
        if i != j:
            bad = {((x,), (y,)) for x in range(len(chains[i]) + 1) for y in range(len(chains[j]) + 1)
                   if y > b and x <= a}
            key = (i, j) if i < j else (j, i)
            touch.setdefault(key, set()).update(bad if i < j else {(y, x) for x, y in bad})
    return Machine([[(x,) for x in range(len(c) + 1)] for c in chains], touch,
                   [(i, 0) for i in range(len(chains))])


def condition_lock(n, gates, bad=None):
    """n keys, one plate for each gate and a bolt. A gate is a list of sides. A side lists what
    must be out of the way: ("key", i) or ("gate", j) for an earlier gate. Key i is in the way at
    bad[i], a gate while it is not dropped. The bolt needs the last gate dropped."""
    bad = bad or [0] * n
    places = [[(0,), (1,)] for _ in range(n)]
    places += [[(d, y) for d in (0, 1) for y in range(len(sides))] for sides in gates]
    places.append([(0,), (1,)])
    touch = {}
    for g, sides in enumerate(gates):
        for y, side in enumerate(sides):
            for kind, i in side:
                if kind == "key":
                    touch.setdefault((i, n + g), set()).add(((bad[i],), (1, y)))
                else:
                    touch.setdefault((n + i, n + g), set()).update(
                        ((0, z), (1, y)) for z in range(len(gates[i])))
    last = n + len(gates) - 1
    touch[last, last + 1] = {((0, z), (1,)) for z in range(len(gates[-1]))}
    return Machine(places, touch, [(i, 0) for i in range(n)] + [(last + 1, 0)])


def compare_lock(d):
    """Keys 2j and 2j + 1 are digit j of X and of Y, d digits each. The bolt needs X <= Y."""
    gates = []
    for j in range(d):
        x, y, c = ("key", 2 * j), ("key", 2 * j + 1), [("gate", j - 1)] if j else []
        gates.append([[y] + c, [x] + c, [x, y]])
    return condition_lock(2 * d, gates, [1, 0] * d)


NETWORKS = {2: [(0, 1)], 3: [(0, 2), (0, 1), (1, 2)], 4: [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]}


def sorter(n, top):
    """n sliders with values 0 to `top`. For every comparison of a sorting network one plate rests
    on the smaller and one on the larger of two values. The last plates, pushed down, show the
    values in order."""
    places, touch, wire = [[(x,) for x in range(top + 1)] for _ in range(n)], {}, list(range(n))
    for a, b in NETWORKS[n]:
        u, v, low = wire[a], wire[b], len(places)
        places.append([(x, s) for x in range(top + 1) for s in (0, 1)])
        places.append([(x,) for x in range(top + 1)])
        for side, w in ((0, u), (1, v)):
            touch[w, low] = {(p, (x, side)) for p in places[w] for x in range(p[0])}
            touch[w, low + 1] = {(p, (x,)) for p in places[w] for x in range(p[0])}
        wire[a], wire[b] = low, low + 1
    return Machine(places, touch, [(i, 0) for i in range(n)] + [(w, 0) for w in wire])


# The general recipe: 37 n + 40 g + 19 parts from a circuit of g NAND gates on n switches

class Circuit:
    """NAND gates with equal gates shared."""

    def __init__(self, n):
        self.n, self.gates, self.index = n, [], {}

    def nand(self, a, b):
        key = (min(a, b), max(a, b))
        if key not in self.index:
            self.index[key] = self.n + len(self.gates)
            self.gates.append(key)
        return self.index[key]

    def neg(self, a):
        return self.nand(a, a)

    def both(self, a, b):
        return self.neg(self.nand(a, b))

    def either(self, a, b):
        return self.nand(self.neg(a), self.neg(b))

    def value(self, out, bits):
        wires = list(bits)
        for a, b in self.gates:
            wires.append(1 - wires[a] * wires[b])
        return wires[out]

    def parts(self):
        return 37 * self.n + 40 * len(self.gates) + 19


def counting_circuit(n, k):
    """At most k of n switches are on. Wire t[j] says that at least j + 1 are."""
    c, t = Circuit(n), []
    for i in range(n):
        new = []
        for j in range(min(i + 1, k + 1)):
            if j == len(t):
                new.append(c.both(i, t[j - 1]) if j else i)
            else:
                new.append(c.nand(c.neg(t[j]), c.nand(i, t[j - 1]) if j else c.neg(i)))
        t = new
    return c, c.neg(t[k])


def comparing_circuit(d):
    """The bolt, switch 2d, is off or X <= Y."""
    c, more = Circuit(2 * d + 1), None
    for j in range(d):
        x, y = 2 * j, 2 * j + 1
        xy = c.nand(x, c.neg(y))
        if more is None:
            more = c.neg(xy)
        else:
            more = c.nand(xy, c.nand(more, c.nand(c.neg(x), y)))
    return c, c.nand(2 * d, more)


# Searches

def straight_middle(most):
    """Three switches in a row, the middle one a straight bar with up to `most` places, the outer
    ones with two. For each number of places between 2 and `most`: can a contact list be exactly
    'at most two are out'? A place of the middle bar lets the outer bars use a product set."""
    answer = {}
    parts = [(), (0,), (1,), (0, 1)]
    for m in range(2, most + 1):
        answer[m] = False
        for cut in range(1, m):
            for choice in product(product(parts, parts), repeat=m):
                if any(p >= cut and (1 in a and 1 in b) for p, (a, b) in enumerate(choice)):
                    continue
                places = [[(0,), (1,)], [(x,) for x in range(m)], [(0,), (1,)]]
                touch = {(0, 1): {((v,), (p,)) for p, (a, _) in enumerate(choice) for v in (0, 1)
                                  if v not in a},
                         (1, 2): {((p,), (v,)) for p, (_, b) in enumerate(choice) for v in (0, 1)
                                  if v not in b}}
                machine = Machine(places, touch, [(0, 0), (1, 0), (2, 0)])
                machine.read = lambda q, cut=cut: (q[0][0], int(q[1][0] >= cut), q[2][0])
                machine.shown = [(0, 0), (0, 0), (2, 0)]
                if not faults(machine, lambda s: sum(s) <= 2):
                    answer[m] = True
                    break
            if answer[m]:
                break
    return answer


def rows_of_three(most=4):
    """Three plates in a row, the outer ones with two places and the middle one with (out, side).
    For every one of the 255 nonempty rules on three switches: the fewest sides of the middle
    plate with which a contact list between neighbours is exactly the rule."""
    pairs = list(product((0, 1), repeat=2))
    boxes = [frozenset((x, z) for x in a for z in b)
             for a in ((0,), (1,), (0, 1)) for b in ((0,), (1,), (0, 1))] + [frozenset()]
    fewest = {}
    for m in range(1, most + 1):
        kinds = {}
        for row in product(boxes, repeat=m):
            good = {p: frozenset(y for y in range(m) if p in row[y]) for p in pairs}
            if any(g and max(g) - min(g) >= len(g) for g in good.values()):
                continue
            # an outer switch changes while the middle plate rests
            if any(good[p] and good[q] and not good[p] & good[q]
                   for p, q in combinations(pairs, 2) if (p[0] == q[0]) != (p[1] == q[1])):
                continue
            rule = frozenset(p for p in pairs if good[p])
            kinds.setdefault(rule, set()).add(tuple(good[p] for p in pairs))
        for low, high in product(kinds, repeat=2):
            if (low, high) in fewest or not (low or high):
                continue
            if any(all(a & b or not (a and b) for a, b in zip(s, t))
                   for s in kinds[low] for t in kinds[high]):
                fewest[low, high] = m
    return fewest


def rows_of_four():
    """Four plates in a row, the outer ones with two places and the two middle ones with (out, side)
    and two sides. The set of all rules on four switches that some contact list between neighbours
    plays exactly, as 16-bit numbers in which bit 8a + 4b + 2c + d stands for the setting abcd."""
    import numpy as np
    flips = lambda t: {t, tuple(t[i ^ 1] for i in range(4)), tuple(t[i ^ 2] for i in range(4)),
                       tuple((v >> 1) | (v & 1) << 1 for v in t)}
    left, outer = set(product(range(4), repeat=4)), []
    while left:
        group, new = set(), {min(left)}
        while new:
            group |= new
            new = {u for t in new for u in flips(t)} - group
        outer.append(min(group))
        left -= group
    blocks = np.arange(1 << 16, dtype=np.uint16)
    block = [[(blocks >> (4 * (2 * b + c)) & 15).astype(np.uint8) for c in (0, 1)] for b in (0, 1)]
    joined = np.array([m not in (6, 9) for m in range(16)])
    found = np.zeros(1 << 16, dtype=bool)
    for first in outer:
        for last in outer:
            f, good = {}, np.ones(1 << 16, dtype=bool)
            for a, b, c, d in product((0, 1), repeat=4):
                mask = sum(1 << (2 * y + z) for y in (0, 1) for z in (0, 1)
                           if first[2 * b + y] >> a & 1 and last[2 * c + z] >> d & 1)
                f[a, b, c, d] = block[b][c] & mask
                good &= joined[f[a, b, c, d]]
            for s in f:
                for k in range(4):
                    if not s[k]:
                        t = s[:k] + (1,) + s[k + 1:]
                        good &= (f[s] & f[t] != 0) | (f[s] == 0) | (f[t] == 0)
            rule = sum((f[s] != 0).astype(np.uint32) << (8 * s[0] + 4 * s[1] + 2 * s[2] + s[3])
                       for s in f)
            found[rule[good]] = True
    rules = set(np.flatnonzero(found).tolist()) - {0}
    for k in range(4):
        rules |= {sum(1 << (i ^ 1 << k) for i in range(16) if r >> i & 1) for r in rules}
    return rules


def reordered(rules):
    """All rules that arise from `rules` by naming the four switches differently."""
    from itertools import permutations
    settings = list(product((0, 1), repeat=4))
    place = {s: i for i, s in enumerate(settings)}
    out = set()
    for p in permutations(range(4)):
        to = [place[tuple(s[k] for k in p)] for s in settings]
        out |= {sum(1 << to[i] for i in range(16) if r >> i & 1) for r in rules}
    return out


def fewest_contacts(word):
    """The fewest contacts with which sliders keep the order of `word`, over all sets of pairs and
    all contacts between them. The strictest contact that lets the word pass is enough."""
    n = max(word) + 1
    poses = [(0,) * n]
    for i in word:
        p = list(poses[-1])
        p[i] += 1
        poses.append(tuple(p))
    top, path = poses[-1], set(poses)
    everything = list(product(*(range(t + 1) for t in top)))
    pairs = list(combinations(range(n), 2))
    for size in range(len(pairs) + 1):
        for chosen in combinations(pairs, size):
            fine = [{(p[i], p[j]) for p in poses} for i, j in chosen]
            if all(p in path or any((p[i], p[j]) not in f for (i, j), f in zip(chosen, fine))
                   for p in everything):
                return size
    return None


def neighbours(word):
    """The number of different pairs of sliders whose steps follow each other."""
    return len({frozenset(p) for p in zip(word, word[1:]) if p[0] != p[1]})


def first_out(n, k):
    return tuple((int(i < k), min(i + 1, k)) for i in range(n))


def show():
    for n in range(2, 7):
        for k in range(1, n):
            m = slack_line([1] * n, k)
            assert not faults(m, lambda s: sum(s) <= k)
            goal = tuple(int(i >= n - k) for i in range(n))
            d = m.distance(first_out(n, k), lambda p: m.read(p) == goal)
            assert d == k * (n - k) + 2 * min(k, n - k)
            print(f"at most {k} of {n} out: {n} plates, {len(m.touch)} contacts, "
                  f"first {k} to last {k} in {d} moves")
    for n, k in ((2, 1), (3, 2), (5, 3)):
        m = quorum(n, k)
        assert not faults(m, lambda s: not s[-1] or sum(s[:-1]) <= n - k)
        print(f"lock that waits for {k} of {n} keys: {n + 1} plates, {len(m.touch)} contacts")
    for word in ((0, 1, 2, 3), (0, 1, 2, 0, 1, 2), (0, 1, 0, 2, 0, 1, 0)):
        m = order_lock(word)
        poses = m.legal()
        end = tuple((word.count(i),) for i in range(max(word) + 1))
        print("order", *word, f": {len(m.places)} sliders, {len(m.touch)} contacts, {len(poses)} "
              f"poses, {m.distance(poses[0], lambda p: p == end)} moves")
    for d in (1, 2, 3):
        m = compare_lock(d)
        print(f"compare two numbers of {d} digits: {len(m.places)} plates, {len(m.touch)} contacts, "
              f"{len(faults(m, comparing(d)))} faults")


def comparing(d):
    return lambda s: not s[-1] or (sum(s[2 * j] << j for j in range(d)) <=
                                   sum(s[2 * j + 1] << j for j in range(d)))


def count():
    print("task | special | general")
    for n, k in ((4, 2), (8, 4), (16, 8)):
        c, _ = counting_circuit(n, k)
        print(f"at most {k} of {n} | {n} | {c.parts()}")
    for d in (1, 4, 8):
        c, _ = comparing_circuit(d)
        print(f"compare {d} digits | {3 * d + 1} | {c.parts()}")


def search():
    print("straight middle bar, at most two of three, by number of places:", straight_middle(4))
    sides = rows_of_three()
    print("rules on three switches by sides of the middle plate:",
          {m: sum(v == m for v in sides.values()) for m in sorted(set(sides.values()))})
    rows = rows_of_four()
    print(f"rules on four switches from a row with two-sided middle plates: {len(rows)} of 65535,"
          f" {len(reordered(rows))} when the order of the switches is free")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--count", action="store_true")
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    (count if args.count else search if args.search else show)()
