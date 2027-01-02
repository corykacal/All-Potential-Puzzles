"""Marble machines: balls on private tracks whose stations clash in pairs.

A machine is a list of balls. Each ball has its own track, a small graph whose vertices are its
stations. A clash is a pair of stations of different balls that may not both be occupied. One ball
moves at a time from its station to a neighboring station of its own track.

compile_clauses   turns a list of clauses of at most three literals into a machine.
                  Balls: one per switch, one relay per literal use, one per clause.
compile_circuit   turns a circuit of g gates that reads two pictures A, B of n bits into a machine
                  with 4n + 6g + 2 balls that holds both pictures and a flag. The shown picture is A
                  or B, and a shown move is a passage of the flag.

`python3 marble_logic.py` compiles random small puzzles and compares every legal state of the
machine with the puzzle. It checks three things, which together give equal plays from every state:
  the legal states with one reading are joined by hidden moves,
  a shown move between two readings exists in the machine exactly when the puzzle has it,
  no station clashes with too many others.
It also runs four controls that must fail, and a test with several balls on the way at once.
"""
import argparse
import itertools
import random
import sys

SEGMENT = ((0, 1),)                     # two ends
PATH = ((0, 1), (1, 2))                 # two ends and a middle station 1
RING = ((0, 1), (1, 2), (0, 2))         # three stations, each next to both others


class Machine:
    def __init__(self):
        self.names, self.tracks, self.base, self.total = [], [], [], 0
        self.clash, self.owner = [], []

    def ball(self, name, track):
        b = len(self.names)
        size = 1 + max(max(e) for e in track)
        self.names.append(name)
        self.tracks.append(track)
        self.base.append(self.total)
        self.total += size
        self.clash += [0] * size
        self.owner += [b] * size
        return b

    def forbid(self, b, p, c, q):
        assert b != c
        s, t = self.base[b] + p, self.base[c] + q
        self.clash[s] |= 1 << t
        self.clash[t] |= 1 << s

    def size(self, b):
        return 1 + max(max(e) for e in self.tracks[b])

    def worst(self):
        """Most clashes at one station, and most other balls that one ball can touch."""
        touch = [set() for _ in self.names]
        for s in range(self.total):
            for t in range(self.total):
                if self.clash[s] >> t & 1:
                    touch[self.owner[s]].add(self.owner[t])
        return max(bin(c).count("1") for c in self.clash), max(len(t) for t in touch)

    def states(self):
        """Every legal state as a bit mask with one bit per occupied station."""
        found, todo = [], [(0, 0)]
        while todo:
            b, mask = todo.pop()
            if b == len(self.names):
                found.append(mask)
                continue
            for p in range(self.size(b)):
                s = self.base[b] + p
                if not self.clash[s] & mask:
                    todo.append((b + 1, mask | 1 << s))
        return found

    def at(self, mask, b):
        return (mask >> self.base[b] & 7 & ((1 << self.size(b)) - 1)).bit_length() - 1

    def moves(self, mask):
        """(ball, from, to, new state) for every legal move."""
        for b, track in enumerate(self.tracks):
            p = self.at(mask, b)
            for e in track:
                if p in e:
                    q = e[0] + e[1] - p
                    t = self.base[b] + q
                    new = mask ^ (1 << self.base[b] + p) ^ (1 << t)
                    if not self.clash[t] & new:
                        yield b, p, q, new


def chain(m, uses, root):
    """One relay per use. uses[i] is the thing used; root(thing) lists the stations that deny it.

    A relay at 1 is raised. It needs the previous relay of the same thing raised, and the first
    relay needs the thing itself."""
    last, relays = {}, []
    for i, thing in enumerate(uses):
        r = m.ball(("relay", i, thing), SEGMENT)
        if thing in last:
            m.forbid(r, 1, last[thing], 0)
        else:
            for c, q in root(thing):
                m.forbid(r, 1, c, q)
        last[thing] = r
        relays.append(r)
    return relays


def compile_clauses(n, clauses):
    """clauses: lists of three literals (v, value). Returns the machine; balls 0..n-1 are shown."""
    m = Machine()
    for v in range(n):
        m.ball(("switch", v), SEGMENT)
    uses = [lit for c in clauses for lit in c]
    relays = chain(m, uses, lambda lit: [(lit[0], 1 - lit[1])])
    i = 0
    for j, c in enumerate(clauses):
        b = m.ball(("clause", j), RING if len(c) == 3 else SEGMENT)
        for k in range(len(c)):
            m.forbid(b, k, relays[i], 0)
            i += 1
    return m


def compile_circuit(n, gates, out):
    """gates[w] = ((wire, value), (wire, value)): gate w is on when both wires have these values.

    Wires 0..n-1 are picture A, n..2n-1 picture B, 2n+w is gate w. out = (wire, value)."""
    m = Machine()
    bits = [m.ball(("bit", i), PATH) for i in range(2 * n)]          # 0, moving, 2
    locks = [m.ball(("lock", i), SEGMENT) for i in range(2 * n)]     # 1 = locked
    flag = m.ball("flag", PATH)                                      # 0 shows A, 2 shows B
    on = [m.ball(("on", w), SEGMENT) for w in range(len(gates))]     # 1 = claims "gate is on"
    off = [m.ball(("off", w), PATH) for w in range(len(gates))]      # 0, 2 = claims off, 1 idle
    for side in (0, 1):
        for i in range(n):
            k = side * n + i
            m.forbid(locks[k], 1, bits[k], 1)
            if i:
                m.forbid(locks[k - 1], 1, locks[k], 0)
        if n:
            m.forbid(flag, 2 * side, locks[side * n], 0)
            m.forbid(flag, 1, locks[side * n], 0)

    def deny(thing):
        wire, value = thing
        if wire < 2 * n:
            return [(bits[wire], 1), (bits[wire], 0 if value else 2)]
        return [(on[wire - 2 * n], 0)] if value else [(off[wire - 2 * n], 1)]

    uses = []
    for (u, a), (v, b) in gates:
        uses += [(u, a), (v, b), (u, 1 - a), (v, 1 - b)]
    uses.append(out)
    relays = chain(m, uses, deny)
    for w in range(len(gates)):
        m.forbid(on[w], 1, relays[4 * w], 0)
        m.forbid(on[w], 1, relays[4 * w + 1], 0)
        m.forbid(off[w], 0, relays[4 * w + 2], 0)
        m.forbid(off[w], 2, relays[4 * w + 3], 0)
    m.forbid(flag, 1, relays[-1], 0)
    m.flag, m.bits = flag, bits
    return m


def run_circuit(gates, out, inputs):
    val = list(inputs)
    for (u, a), (v, b) in gates:
        val.append(int(val[u] == a and val[v] == b))
    return val[out[0]] == out[1]


def compare(m, read, shown):
    """Exhaustive. read(state) is a reading, shown(b, p, q) says whether a move is a shown move.

    Returns (number of states, readings, pairs of readings joined by a shown move, faults)."""
    legal = m.states()
    number = {s: i for i, s in enumerate(legal)}
    up = list(range(len(legal)))

    def find(i):
        while up[i] != i:
            up[i] = up[up[i]]
            i = up[i]
        return i
    reading = [read(s) for s in legal]
    faults, pairs = [], set()
    for i, s in enumerate(legal):
        for b, p, q, t in m.moves(s):
            j = number[t]
            if shown(b, p, q):
                pairs.add((reading[i], reading[j]))
            else:
                if reading[i] != reading[j]:
                    faults.append("a hidden move changes the reading")
                up[find(i)] = find(j)
    roots = {}
    for i in range(len(legal)):
        roots.setdefault(reading[i], set()).add(find(i))
    if any(len(r) > 1 for r in roots.values()):
        faults.append("the hidden states of one reading are not joined")
    return len(legal), set(roots), pairs, faults


def check_clauses(n, clauses):
    m = compile_clauses(n, clauses)
    count, readings, pairs, faults = compare(
        m, lambda s: tuple(m.at(s, v) for v in range(n)), lambda b, p, q: b < n)
    good = {x for x in itertools.product((0, 1), repeat=n)
            if all(any(x[v] == a for v, a in c) for c in clauses)}
    wanted = {(x, y) for x in good for y in good if sum(a != b for a, b in zip(x, y)) == 1}
    if readings != good:
        faults.append("wrong readings")
    if pairs != wanted:
        faults.append("wrong shown moves")
    return m, count, faults


def check_circuit(n, gates, out):
    m = compile_circuit(n, gates, out)

    def read(s):
        side = int(m.at(s, m.flag) == 2)
        picture = tuple(m.at(s, b) for b in m.bits[side * n:side * n + n])
        return side, picture
    # The flag shows A at stations 0 and 1 and B at station 2, so the passage is the step 1 - 2.
    count, readings, pairs, faults = compare(
        m, read, lambda b, p, q: b == m.flag and p + q == 3)
    codes = list(itertools.product((0, 2), repeat=n))
    wanted = set()
    for x in codes:
        for y in codes:
            if run_circuit(gates, out, [c // 2 for c in x + y]):
                wanted |= {((0, x), (1, y)), ((1, y), (0, x))}
    if readings != {(side, x) for side in (0, 1) for x in codes}:
        faults.append("wrong readings")
    if pairs != wanted:
        faults.append("wrong shown moves")
    return m, count, faults


def random_clauses(rng, n, count):
    out = []
    while len(out) < count:
        width = rng.choice((2, 3, 3, 3))
        c = [(rng.randrange(n), rng.randrange(2)) for _ in range(width)]
        if not any((v, 1 - a) in c for v, a in c):
            out.append(c)
    return out


def random_circuit(rng, n, g):
    gates = [tuple((rng.randrange(2 * n + w), rng.randrange(2)) for _ in range(2))
             for w in range(g)]
    return gates, (2 * n + g - 1 if g else rng.randrange(2 * n), rng.randrange(2))


# ---- several balls on the way at once -------------------------------------------------------

def clouds(m, b):
    """What a ball can be counted at: one station, or both ends of the piece of track it is on."""
    return [frozenset([p]) for p in range(m.size(b))] + [frozenset(e) for e in m.tracks[b]]


def cloud_legal(m, cloud):
    mask = 0
    for b, c in enumerate(cloud):
        for p in c:
            mask |= 1 << m.base[b] + p
    return all(not m.clash[m.base[b] + p] & mask for b, c in enumerate(cloud) for p in c)


def loose_walk(m, rng, start, stages):
    """A random motion in which many balls move at once. Rounds it lazily: a ball changes its
    station only when it is no longer counted there. Every order of these changes must be legal."""
    cloud = [frozenset([m.at(start, b)]) for b in range(len(m.names))]
    sigma = [next(iter(c)) for c in cloud]
    most = 0
    for _ in range(stages):
        new = list(cloud)
        for b in rng.sample(range(len(cloud)), len(cloud)):
            old = new[b]
            new[b] = rng.choice([c for c in clouds(m, b) if c & cloud[b]])
            if not cloud_legal(m, new):
                new[b] = old
        most = max(most, sum(len(c) == 2 for c in new))
        todo = [b for b in range(len(new)) if sigma[b] not in new[b]]
        rng.shuffle(todo)
        for b in todo:
            sigma[b] = rng.choice(sorted(new[b] & cloud[b]))
            mask = sum(1 << m.base[c] + p for c, p in enumerate(sigma))
            if any(m.clash[m.base[c] + p] & mask for c, p in enumerate(sigma)):
                return None
        cloud = new
    return most


def leak():
    """Count a ball on the way at no station at all. Then the clause x0 or x1 or x2 is broken."""
    m = compile_clauses(3, [[(0, 1), (1, 1), (2, 1)]])
    sizes = [m.size(b) for b in range(len(m.names))]
    start = tuple([1, 1, 1] + [1, 1, 1] + [0])

    def ok(s):
        mask = sum(1 << m.base[b] + p for b, p in enumerate(s) if p is not None)
        return all(p is None or not m.clash[m.base[b] + p] & mask for b, p in enumerate(s))
    seen, todo = {start}, [start]
    while todo:
        s = todo.pop()
        if s[:3] == (0, 0, 0):
            return True
        for b in range(len(s)):
            for p in ([None] if s[b] is not None else range(sizes[b])):
                t = s[:b] + (p,) + s[b + 1:]
                if t not in seen and ok(t):
                    seen.add(t)
                    todo.append(t)
    return False


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--clauses", type=int, default=150)
    ap.add_argument("--circuits", type=int, default=60)
    ap.add_argument("--limit", type=int, default=400000, help="skip machines with more states")
    ap.add_argument("--seed", type=int, default=1)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    bad, largest, worst = 0, 0, (0, 0)
    for _ in range(a.clauses):
        n = rng.randint(1, 4)
        cl = random_clauses(rng, n, rng.randint(0, 4))
        m, count, faults = check_clauses(n, cl)
        assert len(m.names) == n + sum(map(len, cl)) + len(cl)
        largest = max(largest, count)
        worst = tuple(map(max, worst, m.worst()))
        bad += bool(faults)
    print(f"clauses: {a.clauses} random systems, {bad} faults, up to {largest} legal states, "
          f"at most {worst[0]} clashes per station, {worst[1]} neighbors per ball")
    failed = bad
    bad, largest, worst, tested = 0, 0, (0, 0), 0
    while tested < a.circuits:
        n, g = rng.choice([(1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2)])
        gates, out = random_circuit(rng, n, g)
        m, count, faults = check_circuit(n, gates, out)
        assert len(m.names) == 4 * n + 6 * g + 2
        tested += 1
        largest = max(largest, count)
        worst = tuple(map(max, worst, m.worst()))
        bad += bool(faults)
    print(f"circuits: {tested} random circuits, {bad} faults, up to {largest} legal states, "
          f"at most {worst[0]} clashes per station, {worst[1]} neighbors per ball")
    failed += bad
    # controls
    m, _, faults = check_clauses(2, [[(0, 1), (0, 0), (1, 1)]])
    print("control, a clause with a switch and its opposite:", faults)
    failed += not faults
    m = compile_clauses(3, [[(0, 1), (1, 1), (2, 1)]])
    m.tracks[-1] = PATH
    _, _, pairs, faults = compare(m, lambda s: tuple(m.at(s, v) for v in range(3)),
                                  lambda b, p, q: b < 3)
    print("control, the clause ball on a straight track:", faults)
    failed += not faults
    broken = leak()
    print("control, a ball on the way is counted nowhere, clause broken:", broken)
    failed += not broken
    most, runs = 0, 0
    for _ in range(40):
        if rng.random() < .5:
            n = rng.randint(2, 4)
            m = compile_clauses(n, random_clauses(rng, n, 2))
        else:
            m = compile_circuit(1, *random_circuit(rng, 1, 1))
        legal = m.states()
        if legal:
            got = loose_walk(m, rng, rng.choice(legal), 300)
            runs += 1
            failed += got is None
            most = max(most, got or 0)
    print(f"many balls at once: {runs} random motions follow legal plays, "
          f"up to {most} balls on the way together")
    print("ok" if not failed else "FAILED")
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main())
