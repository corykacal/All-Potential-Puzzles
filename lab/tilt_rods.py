"""Hidden rods that are moved by tilting the box or by slopes on the plates.

Unfinished. The three models below run and agree with each other on all small cases. The note
research/universal/self_acting_rods.md and the proof for every size, proofs/TiltRods.lean, are not
written yet. They are the next step.

square      one rod of proofs/PlatesOnRods.lean with its four places, under tilts
hourglass   one rod for every forbidden position, with a corridor and one hole for every plate
slopes      plates that push a rod with 45 degree faces

Run `python -B lab/tilt_rods.py` for the tables of the note.
"""
from collections import deque
from itertools import combinations, product

L, R, U, D = (-1, 0), (1, 0), (0, 1), (0, -1)
NAME = {(L,): "L", (R,): "R", (U,): "U", (D,): "D",
        (D, L): "SW", (D, R): "SE", (U, R): "NE", (U, L): "NW"}
AXIS = [(L,), (R,), (U,), (D,)]
CORNER = [(D, L), (D, R), (U, R), (U, L)]
TURN = [(D, L), (D, R), (U, R), (U, L)]
SW, SE, NW, NE = (0, 0), (1, 0), (0, 1), (1, 1)
SQUARE = {SW: 0, SE: 1, NW: 2, NE: 2}


def ends(free, start, tilt):
    """Places where a rod can rest after a tilt. It slides in any order along the given directions."""
    seen, todo, rest = {start}, [start], set()
    while todo:
        p, q = todo.pop()
        nxt = [(p + a, q + b) for a, b in tilt if (p + a, q + b) in free]
        rest |= set() if nxt else {(p, q)}
        todo += [w for w in nxt if w not in seen]
        seen |= set(nxt)
    return frozenset(rest)


def steep(free, start, tilt):
    """The same when the rod slides along the second direction only if the first one is blocked."""
    w, (first, second) = start, tilt
    while True:
        a, b = (w[0] + first[0], w[1] + first[1]), (w[0] + second[0], w[1] + second[1])
        if a in free:
            w = a
        elif b in free:
            w = b
        else:
            return w


def cases(table, letter):
    """Every start of one rod while `letter` and some other letter of its rule are true."""
    letters = set(table.values())
    for k in range(2, len(letters) + 1):
        for true in combinations(sorted(letters), k):
            if letter in true:
                free = frozenset(w for w in table if table[w] in true)
                for w in free:
                    yield free, w, letter, table


def run(free, places, tilt):
    return frozenset(e for w in places for e in ends(free, w, tilt))


def frees(tables, letter, word):
    """After `word` no rod rests on a place of `letter`, whatever is true and wherever it started."""
    for table in tables:
        for free, w, l, t in cases(table, letter):
            now = frozenset([w])
            for tilt in word:
                now = run(free, now, tilt)
            if any(t[e] == l for e in now):
                return False
    return True


def shortest(wanted, tilts):
    """The shortest word that frees every (table, letter) of the list, or None when no word does."""
    rods = [c for table, letter in wanted for c in cases(table, letter)]
    start = tuple(frozenset([w]) for _, w, _, _ in rods)
    seen, todo = {start: []}, deque([start])
    while todo:
        now = todo.popleft()
        if all(t[e] != l for (_, _, l, t), s in zip(rods, now) for e in s):
            return seen[now]
        for tilt in tilts:
            nxt = tuple(run(free, s, tilt) for (free, _, _, _), s in zip(rods, now))
            if nxt not in seen:
                seen[nxt] = seen[now] + [tilt]
                todo.append(nxt)
    return None


def show(word):
    return "none" if word is None else " ".join(NAME[t] for t in word)


# --- four home corners -------------------------------------------------------------------------

HOMES = [SW, SE, NE, NW]          # counterclockwise, one corner for each of four colours
HOME_WORD = {0: [(L,), (U,), (R,), (U,)], 1: [(D,), (L,), (U,), (L,)],
             2: [(R,), (D,), (L,), (D,)], 3: [(U,), (R,), (D,), (R,)]}


def homes(colours):
    """Three colours sit in their home corners. The unused corner goes to the colour before it."""
    unused = ({0, 1, 2, 3} - set(colours)).pop()
    return {HOMES[c]: (c if c != unused else (unused - 1) % 4) for c in range(4)}


# --- the hourglass box -------------------------------------------------------------------------

class Hourglass:
    """Plates have five positions, 0 for false and 4 for true. A rod has the places (p, 0) of its
    corridor and the holes (p, 1). Hole p is open when plate p is fully at an end and the forbidden
    position of the rod names the other end. The corridor is open when no plate is at 2."""

    def __init__(self, n, patterns):
        self.n, self.patterns = n, patterns

    def legal(self, x):
        return all(any(z[i] is not None and x[i] != z[i] for i in range(self.n)) for z in self.patterns)

    def hole(self, z, i, t):
        return z[i] is not None and t == (0 if z[i] else 4)

    def free(self, z, t):
        return frozenset([(p, 1) for p in range(self.n) if self.hole(z, p, t[p])]
                         + ([(p, 0) for p in range(self.n)] if 2 not in t else []))

    def turn(self, x, rods, v):
        """Tilt, press plate v by one step, tilt steeply the other way, push. True when it passes."""
        t = [4 * b for b in x]
        for z, w in zip(self.patterns, rods):
            assert ends(self.free(z, t), w, (D, L)) == {(0, 0)}
        step = -1 if x[v] else 1
        t[v] += step
        now = []
        for z in self.patterns:
            assert (0, 0) in self.free(z, t)
            now.append(steep(self.free(z, t), (0, 0), (U, R)))
        for _ in range(3):
            t[v] += step
            if any(w not in self.free(z, t) for z, w in zip(self.patterns, now)):
                return False
        return True

    def free_play(self, x):
        """Fewest plate slides to each position when the rods may move as they like."""
        start = (tuple(4 * b for b in x), tuple((0, 0) for _ in self.patterns))
        dist, todo, best = {start: 0}, deque([start]), {}
        while todo:
            t, rods = state = todo.popleft()
            k = dist[state]
            if all(s in (0, 4) for s in t):
                y = tuple(s == 4 for s in t)
                best[y] = min(k, best.get(y, k))
            for r, w in enumerate(rods):
                free = self.free(self.patterns[r], t)
                for a, b in (L, R, U, D):
                    w2 = (w[0] + a, w[1] + b)
                    nxt = (t, rods[:r] + (w2,) + rods[r + 1:])
                    if w2 in free and dist.get(nxt, k + 1) > k:
                        dist[nxt] = k
                        todo.appendleft(nxt)
            for v in range(self.n):
                for s in (t[v] - 1, t[v] + 1):
                    t2 = t[:v] + (s,) + t[v + 1:]
                    if 0 <= s <= 4 and all(w in self.free(z, t2) for z, w in zip(self.patterns, rods)):
                        nxt = (t2, rods)
                        if dist.get(nxt, k + 2) > k + 1:
                            dist[nxt] = k + 1
                            todo.append(nxt)
        return best


def distances(n, legal, x):
    """Fewest moves of the puzzle from x to every position."""
    dist, todo = {x: 0}, deque([x])
    while todo:
        y = todo.popleft()
        for v in range(n):
            z = y[:v] + (not y[v],) + y[v + 1:]
            if legal(z) and z not in dist:
                dist[z] = dist[y] + 1
                todo.append(z)
    return dist


class Solids:
    """The hourglass box in unit cubes. Plates slide along y. Rods shift along x and z. Every plate
    has a tab that sticks out through a slot in the lid at x = -1."""

    def __init__(self, glass):
        self.g, self.n, self.m = glass, glass.n, len(glass.patterns)
        self.wide = (self.n + 1) * self.m - 1

    def hollow(self, x, y, z):
        n, lane = self.n, self.n + 1
        window = 0 <= x < lane * self.m and x % lane < n
        if y in (-1, 6 * n + 1):
            return window and -1 <= z <= 2
        if not 0 <= y <= 6 * n:
            return False
        if y % 6 == 0:
            return window and 0 <= z <= 1
        return -2 <= x <= self.wide and -1 <= z <= 3 or x == -1 and z >= 4

    def rod(self, r):
        n, x, z = self.n, (self.n + 1) * r, self.g.patterns[r]
        out = {(x, y, 0) for y in range(-1, 6 * n + 2)}
        out |= {(x, y, k) for y in (-1, 6 * n + 1) for k in (-1, 1)}
        for i, t in product(range(n), range(5)):
            if not self.g.hole(z, i, t):
                out.add((x, 6 * i + 1 + t, 1))
            if t == 2:
                out.add((x, 6 * i + 1 + t, -1))
        return out

    def plate(self, i):
        y = 6 * i + 1
        out = {(-2, y, z) for z in range(-1, 4)} | {(-1, y, z) for z in range(3, 6)}
        out |= {(x, y, z) for x in range(-2, self.wide + 1) for z in (-1, 3)}
        return out | {((self.n + 1) * r + i, y, 2) for r in range(self.m)}

    def one_piece(self, cubes):
        """Every cube is joined to every other one through common faces."""
        todo = [next(iter(cubes))]
        seen = set(todo)
        while todo:
            x, y, z = todo.pop()
            for q in ((x + 1, y, z), (x - 1, y, z), (x, y + 1, z), (x, y - 1, z), (x, y, z + 1), (x, y, z - 1)):
                if q in cubes and q not in seen:
                    seen.add(q)
                    todo.append(q)
        return seen == cubes

    def fits(self, plates, rods):
        taken = set()
        parts = [(self.plate(i), d) for i, d in enumerate(plates)]
        parts += [(self.rod(r), d) for r, d in enumerate(rods)]
        for cubes, (a, b, c) in parts:
            moved = {(x + a, y + b, z + c) for x, y, z in cubes}
            if taken & moved or not all(self.hollow(*q) for q in moved):
                return False
            taken |= moved
        return True


# --- slopes ------------------------------------------------------------------------------------

def slopes_reach(n, rules, half, rise, start, loads):
    """Plates have the positions 0 to 2*half. A letter that is pulled back by d lifts its slope by
    min(d, rise). A rule holds its rod when the weighted lifts stay within the slack. Returns the
    positions with every plate at an end that can be reached."""
    full = 2 * half

    def fits(s):
        for rule in rules:
            lift = [min(full - s[i] if b else s[i], rise) for i, b in rule]
            weight, slack = loads[len(rule)]
            if sum(w * f for w, f in zip(weight, lift)) > slack * rise:
                return False
        return True
    first = tuple(full * b for b in start)
    seen, todo = {first}, [first]
    while todo:
        s = todo.pop()
        for i, e in product(range(n), (-1, 1)):
            t = s[:i] + (s[i] + e,) + s[i + 1:]
            if 0 <= t[i] <= full and t not in seen and fits(t):
                seen.add(t)
                todo.append(t)
    return {tuple(v == full for v in s) for s in seen if set(s) <= {0, full}}


SQUARE_LOADS = {1: ((1,), 0), 2: ((1, 1), 1), 3: ((1, 1, 2), 3)}


def square_region(lift, rise):
    """Corner positions (u, v) of a loose rod in the square that clear three lifted slopes."""
    a, b, c = lift
    return {(u, v) for u in range(rise + 1) for v in range(rise + 1)
            if u + v >= a and rise - u + v >= b and rise - v >= c}


def exchange(rise, half=3):
    """Three plates, four forbidden positions. Without cheating 011 never leads to 100."""
    bad = [(False, False, False), (False, False, True), (False, True, False), (True, True, True)]
    rules = [tuple((i, not z[i]) for i in range(3)) for z in bad]
    got = slopes_reach(3, rules, half, rise, (False, True, True), SQUARE_LOADS)
    return got - set(distances(3, lambda x: x not in bad, (False, True, True)))


def puzzles(n, most):
    """Every hourglass with n plates and at most `most` forbidden positions."""
    allp = list(product((False, True), repeat=n))
    for k in range(most + 1):
        for bad in combinations(allp, k):
            yield Hourglass(n, list(bad)), [x for x in allp if x not in bad]


def main():
    print("square rod, shortest words that free one choice, axis tilts and corner tilts")
    for k in range(3):
        print("  choice", k + 1, "|", show(shortest([(SQUARE, k)], AXIS)), "|",
              show(shortest([(SQUARE, k)], CORNER)))
    print("  a plate that stands for two different choices:",
          [show(shortest([(SQUARE, a), (SQUARE, b)], AXIS + CORNER)) for a, b in combinations(range(3), 2)])
    print("  one turn SW SE NE NW frees choice 3, 1, 2 after tilt",
          [next(k for k in range(1, 5) if frees([SQUARE], c, TURN[:k])) for c in (2, 0, 1)])
    print("four home corners:", all(frees([homes(c)], x, HOME_WORD[x])
                                    for c in combinations(range(4), 3) for x in c))
    for n, most in ((1, 2), (2, 4), (3, 2)):
        count = turns = 0
        for g, legal in puzzles(n, most):
            for x in legal:
                want = {y: 4 * k for y, k in distances(n, g.legal, x).items()}
                assert g.free_play(x) == want
                t = [4 * b for b in x]
                for rods in product(*(g.free(z, t) for z in g.patterns)):
                    for v in range(n):
                        assert g.turn(x, rods, v) == g.legal(x[:v] + (not x[v],) + x[v + 1:])
                        turns += 1
            count += 1
        print("hourglass, %d plates: %d puzzles agree with free play, %d turns checked" % (n, count, turns))
    for rise in range(1, 7):
        print("slopes that take %d of 6 steps, cheats:" % rise, sorted(exchange(rise)))


if __name__ == "__main__":
    main()
