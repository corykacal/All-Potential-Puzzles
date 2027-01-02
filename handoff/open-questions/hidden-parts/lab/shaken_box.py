"""Boxes whose hidden parts move on their own. See research/observation/loose_hidden_parts.md.

Run with python3 -B lab/shaken_box.py for the tables. Python 3.10+, standard library.

A box is a list of states, a list of pushes and a function go(push, state) that gives the new
state, or None if the push is blocked. Three questions are answered exactly:

* worst case: can the player surely win if the loose parts move as badly as possible?
* fair chance: how many pushes does aimless fiddling need on average? (fiddle_time)
* tilting: can one tilt bring all loose parts to the wanted ends? (one_tilt)
"""

from fractions import Fraction
from itertools import combinations, product


class Box:
    """states, pushes, go(push, state). `cls(state)` is everything except the loose parts."""

    def __init__(self, states, pushes, go, goal, cls=None, look=None, drift=None):
        self.states = list(states)
        self.pushes = list(pushes)
        self.go = go
        self.goal = goal
        self.cls = cls or (lambda s: s)
        self.look = look or (lambda s: goal(s))
        self.groups = {}
        for s in self.states:
            self.groups.setdefault(self.cls(s), []).append(s)
        # The places the loose parts can move to. By default all places of the class.
        self.drift = drift or (lambda s: self.groups[self.cls(s)])

    def step(self, m, s):
        t = self.go(m, s)
        return s if t is None else t


# Worst case


def only_block(box):
    """True if a push that works leads to the same class from every place of the loose parts."""
    for group in box.groups.values():
        for m in box.pushes:
            out = {box.cls(t) for s in group if (t := box.go(m, s)) is not None}
            if len(out) > 1:
                return False
    return True


def sure_routes(box):
    """For every class with a way of sure pushes to the goal: (length, first push).

    A push is sure if it works from every place of the loose parts. For boxes with
    only_block(box) the player surely wins from every start, if blocked pushes are felt,
    exactly when no class is missing here (loose_iff in proofs/ShakenBox.lean)."""
    best = {c: (0, None) for c, g in box.groups.items() if box.goal(g[0])}
    length = 0
    while True:
        length += 1
        new = {}
        for c, group in box.groups.items():
            if c in best:
                continue
            for m in box.pushes:
                out = [box.go(m, s) for s in group]
                if None not in out and all(
                    box.cls(t) in best for t in out
                ):
                    new[c] = (length, m)
                    break
        if not new:
            return best
        best.update(new)


def sure_win(box, start, feel=True):
    """The least number of pushes that surely suffices from the set `start`, or None.

    General search over sets of states. Exponential, for small boxes only."""
    first = frozenset(start)
    todo, after = [first], {}
    while todo:
        x = todo.pop()
        if x in after:
            continue
        after[x] = []
        if all(box.goal(s) for s in x):
            continue
        for m in box.pushes:
            answers = {}
            for s in x:
                t = box.step(m, s)
                a = (box.go(m, s) is not None if feel else None, box.look(t))
                answers.setdefault(a, set()).update(box.drift(t))
            nexts = [frozenset(y) for y in answers.values()]
            after[x].append(nexts)
            todo.extend(nexts)
    value = {x: 0 for x in after if all(box.goal(s) for s in x)}
    rank = 0
    while True:
        rank += 1
        new = {
            x: rank
            for x, moves in after.items()
            if x not in value and any(all(y in value for y in ys) for ys in moves)
        }
        if not new:
            return value.get(first)
        value.update(new)


# Fair chance


def fiddle_times(states, goal, row):
    """Exact mean number of steps to the goal from every state, as fractions.

    `row(s)` is a dict of the chances of the next state. States are removed one after the other."""
    inner = [s for s in states if not goal(s)]
    out = {s: {t: Fraction(p) for t, p in row(s).items() if p} for s in inner}
    for s in inner:
        assert sum(out[s].values()) == 1
        out[s] = {t: p for t, p in out[s].items() if not goal(t)}
    back = {s: set() for s in inner}
    for s in inner:
        for t in out[s]:
            back[t].add(s)
    cost = {s: Fraction(1) for s in inner}
    left, order = set(inner), []
    while left:
        v = min(left, key=lambda s: (len(out[s]) * len(back[s]), str(s)))
        loop = out[v].pop(v, Fraction(0))
        back[v].discard(v)
        if loop == 1:
            raise ValueError("the goal cannot be reached from some state")
        scale = 1 / (1 - loop)
        out[v] = {t: p * scale for t, p in out[v].items()}
        cost[v] *= scale
        for u in back[v]:
            p = out[u].pop(v)
            cost[u] += p * cost[v]
            for t, q in out[v].items():
                out[u][t] = out[u].get(t, 0) + p * q
                back[t].add(u)
        for t in out[v]:
            back[t].discard(v)
        left.discard(v)
        order.append(v)
    time = {}
    for v in reversed(order):
        time[v] = cost[v] + sum(p * time[t] for t, p in out[v].items())
    for s in states:
        if goal(s):
            time[s] = Fraction(0)
    return time


def fiddle_time(box, start, shake=None):
    """Mean number of pushes, blocked ones included, if every push is drawn with equal chance.

    `shake(s)` is a dict with the chances of the places of the loose parts after a push.
    Without it the parts stay where they are."""
    share = Fraction(1, len(box.pushes))

    def row(s):
        out = {}
        for m in box.pushes:
            t = box.step(m, s)
            for u, p in (shake(t) if shake else {t: 1}).items():
                out[u] = out.get(u, 0) + share * p
        return out

    return fiddle_times(box.states, box.goal, row)[start]


def no_trap_bound(d, far, j=None):
    """Upper bound for boxes without traps: d pushes, every state at most `far` pushes from the
    goal, start `j` pushes away. The staircase reaches it."""
    j = far if j is None else j
    return sum(d**i for i in range(far - j + 1, far + 1))


def paired_bound(d, n, j=None):
    """Upper bound if every push has its own reversal: d pushes, n states outside the goal, start
    `j` pushes away. A straight corridor reaches it."""
    j = n if j is None else j
    return d * (n * j - j * (j - 1) // 2)


# Shapes


def corridor(n):
    """A straight way with n steps. Two pushes, one in each direction."""

    def go(m, s):
        return s + m if 0 <= s + m <= n else None

    return Box(range(n + 1), (1, -1), go, lambda s: s == n)


def staircase(n, d):
    """n steps up. On every step one of d pushes is right. A wrong push drops to the bottom."""

    def go(m, s):
        if s == n:
            return None
        return s + 1 if m == 0 else 0

    return Box(range(n + 1), range(d), go, lambda s: s == n)


def rings(k):
    """Chinese rings. State: bit i is on if ring i is on the bar. Ring 0 always moves, and ring i
    moves if ring i - 1 is on and all rings before it are off."""

    def go(i, s):
        if i == 0 or s % (1 << i) == 1 << (i - 1):
            return s ^ (1 << i)
        return None

    return Box(range(1 << k), range(k), go, lambda s: s == 0)


def room(w, h, walls=()):
    """A ball in a tray of cells. Goal: the last cell. `walls` are pairs of cells."""
    cells = set(product(range(w), range(h)))
    shut = {frozenset(x) for x in walls}

    def go(m, s):
        t = (s[0] + m[0], s[1] + m[1])
        return t if t in cells and frozenset((s, t)) not in shut else None

    return Box(sorted(cells), ((1, 0), (-1, 0), (0, 1), (0, -1)), go, lambda s: s == (w - 1, h - 1))


def hanoi(n):
    """Tower of Hanoi. A push names two pegs, and the smaller top disk moves."""

    def go(m, s):
        for i, p in enumerate(s):
            if p in m:
                return s[:i] + (sum(m) - p,) + s[i + 1 :]
        return None

    return Box(product(range(3), repeat=n), ((0, 1), (0, 2), (1, 2)), go, lambda s: set(s) == {2})


def small_tray():
    """Three numbered tiles in a 2 by 2 tray. A push names a direction of a tile."""

    def go(m, s):
        b = s.index(0)
        x, y = b % 2 - m[0], b // 2 - m[1]
        if not (0 <= x < 2 and 0 <= y < 2):
            return None
        t = list(s)
        t[b], t[2 * y + x] = t[2 * y + x], 0
        return tuple(t)

    pushes = ((1, 0), (-1, 0), (0, 1), (0, -1))
    goal = (1, 2, 3, 0)
    seen, todo = {goal}, [goal]
    while todo:
        s = todo.pop()
        for m in pushes:
            t = go(m, s)
            if t and t not in seen:
                seen.add(t)
                todo.append(t)
    return Box(sorted(seen), pushes, go, lambda s: s == goal)


def pins(k, idle=0):
    """One slider behind k loose pins. It comes out only while all pins are up. `idle` more
    pushes do nothing. States: the pins, or "out"."""
    places = list(product((0, 1), repeat=k))

    def go(m, s):
        return "out" if m == 0 and s != "out" and all(s) else None

    return Box(places + ["out"], range(1 + idle), go, lambda s: s == "out",
               cls=lambda s: "out" if s == "out" else "in")


def pin_shake(k, up=Fraction(1, 2)):
    """After every push each pin is up with chance `up`, independently."""
    dist = {}
    for s in product((0, 1), repeat=k):
        p = Fraction(1)
        for x in s:
            p *= up if x else 1 - up
        dist[s] = p
    return lambda s: {s: 1} if s == "out" else dist


def two_exits():
    """One loose part always blocks one of two exits."""
    table = {("a", 0): 2, ("a", 2): 0, ("b", 1): 2, ("b", 2): 1}
    return Box(range(3), "ab", lambda m, s: table.get((m, s)), lambda s: s == 2,
               cls=lambda s: s == 2)


def slippery():
    """Every pair of states has a sure exit, but silent play fails. See feeling_needed."""
    table = {(0, 0): 4, (0, 1): 5, (0, 2): 0, (1, 4): 0, (1, 5): 1, (1, 0): 2,
             (2, 2): 4, (2, 3): 5, (2, 0): 2, (3, 4): 2, (3, 5): 3, (3, 2): 0}
    return Box(range(6), range(4), lambda m, s: table.get((m, s)), lambda s: s >= 4,
               cls=lambda s: s // 2)


# Tilting


def _solve(rows, rhs):
    """A solution of a linear system as fractions, or None if there is none or not only one."""
    a = [[Fraction(x) for x in r] + [Fraction(b)] for r, b in zip(rows, rhs)]
    n = len(a[0]) - 1
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(a)) if a[i][c]), None)
        if p is None:
            return None
        a[r], a[p] = a[p], a[r]
        a[r] = [x / a[r][c] for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c]:
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[r])]
        r += 1
    if any(row[n] for row in a[r:]):
        return None
    return [a[i][n] for i in range(n)]


def conflict(wanted):
    """The smallest group of loose parts that no tilt can serve together, or None.

    `wanted` lists one vector for each part: the direction of its channel, pointing to the end
    where the part has to lie. A tilt g brings part i there if g has a positive product with
    vector i. By Gordan's theorem this is possible for all parts unless some of the vectors have a
    sum with positive weights that is zero, and then at most dimension + 1 of them do."""
    dim = len(wanted[0])
    for size in range(1, dim + 2):
        for group in combinations(range(len(wanted)), size):
            rows = [[wanted[i][a] for i in group] for a in range(dim)] + [[1] * size]
            w = _solve(rows, [0] * dim + [1])
            if w and all(x > 0 for x in w):
                return group
    return None


def one_tilt(wanted):
    return conflict(wanted) is None


def tilt_patterns(channels):
    """How many of the 2^k ways to place k loose parts at the ends of their channels can be
    reached by one tilt."""
    return sum(
        one_tilt([tuple(s * x for x in c) for s, c in zip(signs, channels)])
        for signs in product((1, -1), repeat=len(channels))
    )


def main():
    print("Mean number of random pushes, exact")
    shapes = [
        ("corridor, 8 steps", corridor(8), 0),
        ("open tray 3 x 3", room(3, 3), (0, 0)),
        ("open tray 5 x 5", room(5, 5), (0, 0)),
        ("three tiles in a 2 x 2 tray, far", small_tray(), None),
        ("Tower of Hanoi, 3 disks", hanoi(3), (0, 0, 0)),
        ("Tower of Hanoi, 4 disks", hanoi(4), (0,) * 4),
        ("Chinese rings, 3 rings", rings(3), 7),
        ("Chinese rings, 5 rings", rings(5), 31),
        ("Chinese rings, 5 rings, far end", rings(5), 16),
        ("staircase, 4 steps, 4 pushes", staircase(4, 4), 0),
        ("staircase, 5 steps, 5 pushes", staircase(5, 5), 0),
    ]
    for name, box, start in shapes:
        d, n = len(box.pushes), sum(not box.goal(s) for s in box.states)
        if start is None:
            start = max(box.states, key=lambda s: sure_routes(box)[s][0])
        t = fiddle_time(box, start)
        top = no_trap_bound(d, n) if "stair" in name else paired_bound(d, n)
        print(f"  {name:34} states {n + 1:3}  pushes {d}  mean {float(t):12.2f}  = {t}  bound {top}")
    for k in range(1, 6):
        print(f"  slider behind {k} loose pins: even {fiddle_time(pins(k), (0,) * k, pin_shake(k))}"
              f"  falling 2:1 {fiddle_time(pins(k), (0,) * k, pin_shake(k, Fraction(1, 3)))}")
    print("Parts   loose pins   Chinese rings, far end   staircase")
    for k in range(1, 10):
        print(f"  {k}  {2**k}  {paired_bound(k, 2**k - 1)}  {no_trap_bound(k, k)}")
    print("Ways to place k parts by one tilt in space, of 2^k")
    curve = [(1, i, i * i) for i in range(1, 8)]
    for k in range(1, 8):
        print(f"  {k}: {tilt_patterns(curve[:k])} of {2**k}")


if __name__ == "__main__":
    main()
